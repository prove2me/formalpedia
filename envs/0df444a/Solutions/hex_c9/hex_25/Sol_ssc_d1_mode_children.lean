-- Prove2me | solution 1 for ssc_d1_mode_children
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:36.239595+00:00
-- url     : https://prove2.me/submissions/e3358c0d-473d-478d-880f-485716ba2dbd

import Definitions.hex_c5.hex_25.Def_SscModes
private theorem evalOnPool {R σ : Type} [CommSemiring R] [Fintype σ] (x : σ → R)
    (P : MvPolynomial σ R) (pool : Finset (σ →₀ ℕ)) (contains : P.support ⊆ pool) :
    MvPolynomial.eval x P = Finset.univ.sum (fun d : ↥pool =>
      P.coeff d.val * Finset.univ.prod (fun i => x i ^ d.val i)) := by
  classical
  rw [MvPolynomial.eval_eq']
  change _ = pool.attach.sum (fun d => P.coeff d.val * Finset.univ.prod (fun i => x i ^ d.val i))
  rw [Finset.sum_attach pool (fun d => P.coeff d * Finset.univ.prod (fun i => x i ^ d i))]
  apply Finset.sum_subset contains
  intro d _ hd
  simp [MvPolynomial.notMem_support_iff.mp hd]

theorem solution {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ}
    {m : Fin r → Fin r → ℕ} (P : Ssc.D1.Rows (R := R) b m) (L : Ssc.D1.SourceForms (R := R) b m) :
    Ssc.D1.groupsValue P L =
      Finset.univ.sum (fun β : Ssc.D1.Tuple P => Finset.univ.prod (Ssc.D1.childValue P L β)) := by
  classical
  let src := fun (x : ∀ g, Fin (b g)) (t s : Fin r) (d : ↥(Ssc.D1.possibleModes P t)) =>
    Finset.univ.prod (fun z : Fin (m t s) => (L t s z (x s)) ^ (d.val ⟨s,z⟩))
  let row := fun (x : ∀ g, Fin (b g)) (t : Fin r) (d : ↥(Ssc.D1.possibleModes P t)) =>
    (P t (x t)).coeff d.val * Finset.univ.prod (fun s => src x t s d)
  have expand (x : ∀ g, Fin (b g)) (t : Fin r) :
      MvPolynomial.eval (fun z : Ssc.D1.Incoming m t => L t z.1 z.2 (x z.1))
        (P t (x t)) = Finset.univ.sum (row x t) := by
    have incl : (P t (x t)).support ⊆ Ssc.D1.possibleModes P t :=
      Finset.subset_biUnion_of_mem (fun v => (P t v).support) (Finset.mem_univ (x t))
    rw [evalOnPool _ _ _ incl]
    apply Finset.sum_congr rfl
    intro d _
    exact congrArg (fun y => (P t (x t)).coeff d.val * y)
      (Fintype.prod_sigma (fun z : Ssc.D1.Incoming m t => (L t z.1 z.2 (x z.1)) ^ d.val z))
  have regroup (β : Ssc.D1.Tuple P) (x : ∀ g, Fin (b g)) :
      Finset.univ.prod (fun t => row x t (β t)) = Finset.univ.prod (fun s =>
        (P s (x s)).coeff (β s).val * Finset.univ.prod (fun t => src x t s (β t))) := by
    dsimp only [row]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm]
  unfold Ssc.D1.groupsValue
  simp_rw [expand, Fintype.prod_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  simp_rw [regroup]
  unfold Ssc.D1.childValue
  rw [Fintype.prod_sum]
