-- Prove2me | solution 1 for ssc_d1_greedy_checks
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:54.237486+00:00
-- url     : https://prove2.me/submissions/2b44f96f-3a5d-4ec8-a2f7-6b97194293d5

import Theorems.hex_2f.hex_93.Thm_ssc_d1_assigned_slots
import Theorems.hex_32.hex_ec.Thm_ssc_d1_group_ports
import Theorems.hex_10.hex_54.Thm_ssc_d1_packing_padding
import Theorems.hex_c1.hex_1b.Thm_ssc_d1_port_owner


theorem solution {A : Type} (G : Ssc.D1.PortNetwork A) (s a u Δ : ℕ) (valid : G.Valid Δ)
    (pos : 0<G.edges) (width : 0<u ∧ u≤G.edges ∧ u≤a) (degree : 2*2^a≤Δ) (small : (2^a)^1000≤s)
    (sparse : 2*(64^a*64^a)^2*Δ≤G.edges) (room : (64^a*64^a)*2^a≤G.edges) :
    (Ssc.D1.greedyPlan G a Δ valid).Pass s u Δ := by
  let plan := Ssc.D1.greedyPlan G a Δ valid
  let H := Ssc.D1.packetCopies G.edges a
  let K := Fin H × Ssc.D1.Labels a 64
  let ends := fun e => (Ssc.D1.portOwner G.leftPort valid.1 e,Ssc.D1.portOwner G.rightPort valid.2.1 e)
  let colors := Ssc.D1.greedyColoring ends (64^a) (Nat.pow_pos (by decide))
  let labels := Ssc.D1.packingLabels ends a 64 (by decide)
  have left := ssc_d1_port_owner G.leftPort valid.1
  have right := ssc_d1_port_owner G.rightPort valid.2.1
  have ld (v) : (Finset.univ.filter (fun e => (ends e).1=v)).card≤Δ := (left.2 v).le.trans (valid.2.2.1 v)
  have rd (v) : (Finset.univ.filter (fun e => (ends e).2=v)).card≤Δ := (right.2 v).le.trans (valid.2.2.2 v)
  obtain ⟨loadCap,volume⟩ := ssc_d1_packing_padding ends (64^a) Δ (2^a) (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
    ld rd sparse room
  have cap (label : Ssc.D1.Labels a 64) :
      (Finset.univ.filter (fun e => labels e=label)).card ≤ H*2^a := by
    have same : Finset.univ.filter (fun e => labels e=label)=
        Finset.univ.filter (fun e => Ssc.D1.edgeColor ends colors e=Ssc.D1.labelDigits.symm label) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact Ssc.D1.labelDigits.eq_symm_apply.symm
    rw [same]
    exact loadCap _
  have addr := ssc_d1_assigned_slots (H:=H) (Nat.zero_lt_succ _) labels cap
  have group (i : Fin a) (e : Fin G.edges) :
      Ssc.D1.tileGroups (fun key : K => key.2 i) (Ssc.D1.tileAt plan.place i.val e)=labels e i := addr.2 i e
  have size : (H*2^a)*(64*64)^a≤3*G.edges := by
    rw [mul_pow]
    exact volume
  refine ⟨pos,width.1,width.2.1,width.2.2,degree,fun _ _ eq => addr.1 eq,?_,?_,?_,small,?_⟩
  · intro i v e he
    have g := congrArg Prod.fst (group i e)
    change (plan.layoutAt i).rowSide e=finFunctionFinEquiv.symm (colors.1 (Ssc.D1.portOwner G.leftPort valid.1 e)) i at g
    rw [(left.1 v e).mpr he] at g
    exact g
  · intro i v e he
    have g := congrArg Prod.snd (group i e)
    change (plan.layoutAt i).colSide e=finFunctionFinEquiv.symm (colors.2 (Ssc.D1.portOwner G.rightPort valid.2.1 e)) i at g
    rw [(right.1 v e).mpr he] at g
    exact g
  · change H*(64*64)^a*2^a≤3*G.edges
    exact (show H*(64*64)^a*2^a=H*2^a*(64*64)^a by ring) ▸ size
  · intro i g
    let L := plan.layoutAt i
    have rows : L.rowSide=(fun e => (labels e i).1) := funext (fun e => congrArg Prod.fst (group i e))
    have cols : L.colSide=(fun e => (labels e i).2) := funext (fun e => congrArg Prod.snd (group i e))
    have count := (ssc_d1_group_ports labels (H*2^a) cap size i g).2.2
    change 8*((Ssc.D1.portsIn L.rowSide g).card+(Ssc.D1.portsIn L.colSide g).card)≤G.edges
    rw [rows,cols]
    unfold Ssc.D1.portsIn
    have arith (v : ℕ) (h : v*64≤6*G.edges) : 8*v≤G.edges := by omega
    exact arith _ count
