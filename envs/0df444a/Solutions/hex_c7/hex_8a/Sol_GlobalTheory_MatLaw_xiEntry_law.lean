-- Prove2me | solution 1 for GlobalTheory.MatLaw.xiEntry_law
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:14:27.135108+00:00
-- url     : https://prove2.me/submissions/270a6469-ad73-40f8-9153-166f5114952d

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_DatumLaw_phiAt_source
import Theorems.hex_0a.hex_8b.Thm_GlobalTheory_DatumLaw_phiAt_target
import Theorems.hex_d5.hex_e3.Thm_GlobalTheory_MatLaw_exists_lift
import Theorems.hex_ca.hex_b3.Thm_GlobalTheory_MatLaw_muAt_det
import Theorems.hex_22.hex_62.Thm_GlobalTheory_Proof_NormalFormAtPrime_intAt_pow_mono
import Theorems.hex_f5.hex_36.Thm_GlobalTheory_Proof_NormalFormAtPrime_intAt_pow_mul
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero
import Theorems.hex_28.hex_d5.Thm_GlobalTheory_Proof_rationalFractions_represent_primeNormQuotient_valsQ_reps
import Theorems.hex_cb.hex_ce.Thm_GlobalTheory_Proof_unipotentRadicals_act_affine_unfoldingSpaces_unfoldingAffineLinearMap_apply_freeEntry
import Theorems.hex_2d.hex_df.Thm_GlobalTheory_QNormal_intHom_iff
import Theorems.hex_eb.hex_f7.Thm_GlobalTheory_TopLaw_LevAt_inv
import Theorems.hex_a1.hex_db.Thm_GlobalTheory_TopLaw_rhoT_inv
import Theorems.hex_a6.hex_06.Thm_GlobalTheory_UnfoldLaw_affineFreeParam_first_sub_eq_linearPart
import Theorems.hex_55.hex_9e.Thm_GlobalTheory_UnfoldLaw_chArg_add_smul
import Theorems.hex_c8.hex_bb.Thm_GlobalTheory_UnfoldLaw_chArg_depth
import Theorems.hex_21.hex_70.Thm_GlobalTheory_UnfoldLaw_characterArgument_first_parabolic_shift
import Theorems.hex_79.hex_5b.Thm_GlobalTheory_UnfoldLaw_det_first_parabolic_eq_det_block
import Theorems.hex_a1.hex_85.Thm_GlobalTheory_UnfoldLaw_exists_move
import Theorems.hex_08.hex_d9.Thm_GlobalTheory_UnfoldLaw_jat_le
import Theorems.hex_2f.hex_29.Thm_GlobalTheory_UnfoldLaw_linPart_single
import Theorems.hex_96.hex_00.Thm_GlobalTheory_UnfoldLaw_movedHom_bdd
import Theorems.hex_60.hex_00.Thm_GlobalTheory_UnfoldLaw_phiAt_mod
import Theorems.hex_ce.hex_13.Thm_GlobalTheory_UnfoldLaw_sum_reps_equiv
import Theorems.hex_89.hex_1e.Thm_GlobalTheory_UnfoldTwoSided_chArg_right
import Theorems.hex_70.hex_96.Thm_GlobalTheory_UnfoldTwoSided_conj_mem
import Theorems.hex_55.hex_4a.Thm_GlobalTheory_UnfoldTwoSided_degOne_bad
import Theorems.hex_aa.hex_db.Thm_GlobalTheory_UnfoldTwoSided_exists_move_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace XiEntryProof

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
open GlobalTheory GlobalTheory.UnfoldTwoSided
open Proof.NormalFormAtPrime Proof.boxSum_ne_zero_invariant_affineChange
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] {P : HeightOneSpectrum (𝓞 E)} {n' c' n c : ℕ}

private theorem unfold_change [CharZero K] (hP : IndefiniteRowSideFullHecke.SourceLatticeInvariance.DegOneUnram P) {psi : E → K} {D : ℕ}
    (hD : 1 ≤ D) (hpsi : CharTo P D psi) (H : AddSubgroup ((Fin (n' + c') → E) →ₗ[E] (Fin (n + c) → E)))
    (hq : ∀ z ∈ H, (qOf P : E) • z ∈ H) {m : ℕ} (hb : ∀ z ∈ H, IntHom P ((qOf P : E) ^ m • z))
    (hb' : ∀ z, IntHom P z → (qOf P : E) ^ m • z ∈ H) (hch : ∀ z ∈ H, IntAt P ((qOf P : E) ^ D * Loc.chArg z))
    {Psi : Loc.SF E K (n' + c') (n + c)} (hs : ∀ y, Psi y ≠ 0 → y ∈ H) (hi : ∀ y, ∀ z ∈ H, Psi (y + (qOf P : E) • z) = Psi y)
    (σ : ((Fin (n' + c') → E) →ₗ[E] (Fin (n + c) → E)) →ₗ[E] ((Fin (n' + c') → E) →ₗ[E] (Fin (n + c) → E)))
    (hH : ∀ z, σ z ∈ H ↔ z ∈ H) {a b : K} (law : ∀ y, Psi (σ y) * a = b * Psi y)
    {xj xj' : (Fin n' → E) →ₗ[E] (Fin n → E)} (T : (Loc.FC n' c' n c → E) ≃ (Loc.FC n' c' n c → E))
    (hT : ∀ t, σ (Loc.xx1 xj t) = Loc.xx1 xj' (T t)) {d : E}
    (hd : ∀ t, Loc.chArg (σ (Loc.xx1 xj t)) = Loc.chArg (Loc.xx1 xj t) + d) {A B : ℕ} (hA : m ≤ A) (hB : m + D ≤ B) (wt : K) :
    Loc.E1 psi (LocE.valsQ E (qOf P) A B) wt Psi xj' * a =
      (psi d)⁻¹ * b * Loc.E1 psi (LocE.valsQ E (qOf P) A B) wt Psi xj := by
  have integralNeg {a : E} (ha : IntAt P a) : IntAt P (-a) := (GlobalTheory.TopStep.intRing P).neg_mem ha
  have integralAdd {a b : E} (ha : IntAt P a) (hb : IntAt P b) : IntAt P (a + b) := (GlobalTheory.TopStep.intRing P).add_mem ha hb
  have integralZero : IntAt P (0 : E) := (GlobalTheory.TopStep.intRing P).zero_mem
  have q0 := qOf_ne_zero P
  have hqk : ∀ k : ℕ, ∀ z ∈ H, (qOf P : E) ^ k • z ∈ H := fun k z hz => by
    induction k with
    | zero => simpa using hz
    | succ k ih => rw [pow_succ', mul_smul]; exact hq _ ih
  have hneg : ∀ {u : E}, IntAt P ((qOf P : E) ^ D * u) → IntAt P ((qOf P : E) ^ D * -u) := fun h => by
    simpa using integralNeg h
  have hpt : ∀ t, integrand psi Psi xj' (T t) * a = (psi d)⁻¹ * b * integrand psi Psi xj t := by
    intro t
    unfold integrand
    rw [← hT, mul_right_comm, law]
    by_cases h0 : Psi (Loc.xx1 xj t) = 0
    · simp [h0]
    have a1 := hch _ (hs _ h0)
    have a2 := hch _ ((hH _).2 (hs _ h0))
    rw [hd] at a2 ⊢
    have a3 : IntAt P ((qOf P : E) ^ D * d) := by
      convert integralAdd a2 (hneg a1) using 1
      ring
    have a4 := hpsi.1 _ _ a3 (hneg a3)
    rw [add_neg_cancel, hpsi.2 0 (integralZero)] at a4
    rw [neg_add, hpsi.1 _ _ (hneg a1) (hneg a3), ← eq_inv_of_mul_eq_one_right a4.symm]
    ring
  have hsupp : ∀ y t, integrand psi Psi y t ≠ 0 → t ∈ lat P (Loc.FC n' c' n c) ((qOf P : E) ^ A) := fun y t h p => by
    have := (intHom_iff _).1 (hb _ (hs _ (left_ne_zero_of_mul h))) p.1.2 p.1.1
    rw [LinearMap.smul_apply, Pi.smul_apply, Proof.unipotentRadicals_act_affine_unfoldingSpaces.unfoldingAffineLinearMap_apply_freeEntry] at this
    exact intAt_pow_mono hA this
  let M : AddSubgroup (Loc.FC n' c' n c → E) :=
    H.comap (((qOf P : E) ^ D)⁻¹ • Proof.unipotentRadicals_act_affine_unfoldingSpaces.linPart (0 : (Fin n' → E) →ₗ[E] (Fin n → E))).toAddMonoidHom
  have mM : ∀ u, u ∈ M ↔ ((qOf P : E) ^ D)⁻¹ • Proof.unipotentRadicals_act_affine_unfoldingSpaces.linPart (0 : (Fin n' → E) →ₗ[E] (Fin n → E)) u ∈ H :=
    fun u => Iff.rfl
  have key := sum_reps_equiv (M₀ := lat P (Loc.FC n' c' n c) ((qOf P : E) ^ B)⁻¹) (M := M)
    (M₁ := lat P (Loc.FC n' c' n c) ((qOf P : E) ^ A)) (Fintype.piFinset fun _ => LocE.valsQ E (qOf P) A B)
    (fun u hu => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hB
      have h1 : IntHom P (((qOf P : E) ^ (m + D + k))⁻¹ • Proof.unipotentRadicals_act_affine_unfoldingSpaces.linPart (0 : (Fin n' → E) →ₗ[E] (Fin n → E)) u) :=
        (intHom_iff _).2 fun s l => by
          rw [LinearMap.smul_apply, Pi.smul_apply, linPart_single, smul_eq_mul]
          split_ifs
          · exact hu _
          · simpa using integralZero
      rw [mM]
      convert hqk k _ (hb' _ h1) using 1
      rw [smul_smul, smul_smul]
      congr 1
      field_simp
      ring)
    (fun u hu p => by
      have := (intHom_iff _).1 (hb _ (hqk D _ ((mM u).1 hu))) p.1.2 p.1.1
      rw [smul_inv_smul₀ (pow_ne_zero _ q0), LinearMap.smul_apply, Pi.smul_apply, linPart_single, dif_pos p.2] at this
      exact intAt_pow_mono hA this)
    (fun s hs s' hs' h => funext fun i => (Proof.rationalFractions_represent_primeNormQuotient.valsQ_reps E P hP A B).1 _ (Fintype.mem_piFinset.1 hs i) _
      (Fintype.mem_piFinset.1 hs' i) (h i))
    (fun v hv => by
      choose s hs hs' using fun i => (Proof.rationalFractions_represent_primeNormQuotient.valsQ_reps E P hP A B).2 (v i) (hv i)
      exact ⟨s, Fintype.mem_piFinset.2 hs, hs'⟩)
    T (fun s t => by
      rw [mM, mM, ← affineFreeParam_first_sub_eq_linearPart xj', ← affineFreeParam_first_sub_eq_linearPart xj, ← hT, ← hT, ← map_sub, ← map_smul, hH])
    (fun t => integrand psi Psi xj' t * a)
    (fun t u hu => by
      obtain ⟨z, hz, e⟩ : ∃ z ∈ H, Loc.xx1 xj' (t + u) = Loc.xx1 xj' t + (qOf P : E) ^ D • z :=
        ⟨_, (mM u).1 hu, by rw [smul_inv_smul₀ (pow_ne_zero _ q0), ← sub_eq_iff_eq_add', affineFreeParam_first_sub_eq_linearPart, add_sub_cancel_left]⟩
      unfold integrand
      rw [e]
      generalize Loc.xx1 xj' t = y
      have e1 : Psi (y + (qOf P : E) ^ D • z) = Psi y := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD
        rw [pow_add, pow_one, mul_smul, hi _ _ (hqk d z hz)]
      rw [e1]
      by_cases h0 : Psi y = 0
      · simp [h0]
      have a1 := integralNeg (hch _ hz)
      rw [chArg_add_smul, neg_add, hpsi.1 _ _ (hneg (hch _ (hs _ h0))) (intAt_pow_mul D a1), hpsi.2 _ a1, mul_one])
    (fun t h => hsupp _ t (left_ne_zero_of_mul h))
    (fun t h => hsupp xj t (right_ne_zero_of_mul (hpt t ▸ h)))
  simp only [hpt] at key
  rw [← Finset.mul_sum, ← Finset.sum_mul] at key
  unfold Loc.E1
  unfold integrand at key
  rw [mul_assoc, ← key]
  ring
end

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
open GlobalTheory GlobalTheory.UnfoldTwoSided
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ}

private theorem xiAt_change (hP1 : ∀ P : rowSG Pr sel mu, IndefiniteRowSideFullHecke.SourceLatticeInvariance.DegOneUnram P.1) (hL : L.Ok Ch sel mu cst G m2) {i : ℕ} (hi : i < m2)
    (al : L.β i) (be : L.β (i + 1)) (P : rowSG Pr sel mu)
    (σ : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)) →ₗ[X.E] HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)))
    (hH : ∀ z, σ z ∈ movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) (L.h i al P) (L.h (i + 1) be P) ↔
      z ∈ movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) (L.h i al P) (L.h (i + 1) be P))
    {a b : X.K} (law : ∀ y, PhiAt Ch mu cst.sharp i P.1 ((L.h (i + 1) be P).symm.toLinearMap ∘ₗ σ y ∘ₗ (L.h i al P).toLinearMap) * a =
      b * PhiAt Ch mu cst.sharp i P.1 ((L.h (i + 1) be P).symm.toLinearMap ∘ₗ y ∘ₗ (L.h i al P).toLinearMap))
    {x x' : HomE X.E (R.N i) (R.N (i + 1))}
    (T : (Loc.FC (R.N i) (cOf R i) (R.N (i + 1)) (cOf R (i + 1)) → X.E) ≃ (Loc.FC (R.N i) (cOf R i) (R.N (i + 1)) (cOf R (i + 1)) → X.E))
    (hT : ∀ t, σ (Loc.xx1 x t) = Loc.xx1 x' (T t)) {d : X.E}
    (hd : ∀ t, Loc.chArg (σ (Loc.xx1 x t)) = Loc.chArg (Loc.xx1 x t) + d) :
    XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) x' * a =
      (cst.psi P d)⁻¹ * b * XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) x := by
  have hm := hL.hm
  have hch := chArg_depth hL hi al be P
  have hdeep := fun A B hA hB => hL.deep A B hA hB i hi al be P
  generalize L.h i al P = h' at *
  generalize L.h (i + 1) be P = h at *
  obtain ⟨m, hb, hb'⟩ : ∃ m : ℕ,
      (∀ z ∈ movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) h' h,
        IntHom P.1 ((qOf P.1 : X.E) ^ m • z)) ∧ ∀ z, IntHom P.1 z → (qOf P.1 : X.E) ^ m • z ∈
          movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) h' h :=
    movedHom_bdd _ _ h' h
  obtain ⟨hs, hinv⟩ := phiAt_mod Ch mu cst.sharp (i := i) (by omega) P.1
  have key := unfold_change (K := X.K) (hP1 P) (n' := R.N i) (c' := cOf R i) (n := R.N (i + 1)) (c := cOf R (i + 1))
    (hL.cst_ok.D_pos P) ⟨hL.cst_ok.psi_add P, hL.cst_ok.psi_int P⟩
    (movedHom (lamYat (Pr := Pr) (R := R) i P.1) (lamYat (Pr := Pr) (R := R) (i + 1) P.1) h' h)
    (fun z hz v hv => by
      rw [LinearMap.smul_apply, map_smul, Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (hz v hv) _)
    hb hb' hch (Psi := omPhi Ch sel mu cst i P h' h)
    (fun y hy => hs _ (right_ne_zero_of_mul hy))
    (fun y z hz => by
      unfold omPhi Loc.om
      rw [← hinv (h.symm.toLinearMap ∘ₗ y ∘ₗ h'.toLinearMap) (h.symm.toLinearMap ∘ₗ z ∘ₗ h'.toLinearMap) hz,
        LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul])
    σ hH (a := a) (b := b)
    (fun y => by
      unfold omPhi Loc.om
      rw [mul_assoc, law]
      ring)
    T hT hd
    (A := cst.A + m) (B := cst.B + (m + cst.D P)) (by omega) (by omega) (((qOf P.1 : X.K) ^ (cst.B + (m + cst.D P)))⁻¹)
  have hd := hdeep (cst.A + m) (cst.B + (m + cst.D P)) (by omega) (by omega)
  unfold XiAt
  rw [← hd, mul_assoc, mul_left_comm (_ * _)]
  exact congrArg _ key
end

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
open GlobalTheory GlobalTheory.UnfoldTwoSided
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ}

private theorem xiAt_left (hP1 : ∀ P : rowSG Pr sel mu, IndefiniteRowSideFullHecke.SourceLatticeInvariance.DegOneUnram P.1) (hL : L.Ok Ch sel mu cst G m2) {i : ℕ} (hi : i < m2)
    (al : L.β i) (be : L.β (i + 1)) (P : rowSG Pr sel mu) {r : AutY X R (i + 1)} {g : Sp X.E (R.N (i + 1)) ≃ₗ[X.E] Sp X.E (R.N (i + 1))}
    (hr : r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp (i + 1) P.1) (L.h (i + 1) be P))
    (hg : ∀ x, r (Loc.inX X.E (R.N (i + 1)) (cOf R (i + 1)) x) = Loc.inX X.E (R.N (i + 1)) (cOf R (i + 1)) (g x))
    (x : HomE X.E (R.N i) (R.N (i + 1))) :
    XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) (g.toLinearMap ∘ₗ x) *
        muAt Ch sel mu cst i P ((LinearEquiv.det g : X.Eˣ) : X.E) =
      chiInv Ch sel mu cst (i + 1) P (L.h (i + 1) be P) r * XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) x := by
  have hm := hL.hm
  have hc : 1 ≤ cOf R (i + 1) := by unfold cOf; omega
  have hc' : cOf R i = cOf R (i + 1) + 1 := by unfold cOf; omega
  have hk := conj_mem hr
  have hdet : LinearEquiv.det ((L.h (i + 1) be P)⁻¹ * r * L.h (i + 1) be P) = LinearEquiv.det g := by
    rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm, det_first_parabolic_eq_det_block hr.1.1 hg]
  have hmove : ∀ y : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)),
      (L.h (i + 1) be P).symm.toLinearMap ∘ₗ (r.toLinearMap ∘ₗ y) ∘ₗ (L.h i al P).toLinearMap =
        ((L.h (i + 1) be P)⁻¹ * r * L.h (i + 1) be P).toLinearMap ∘ₗ
          ((L.h (i + 1) be P).symm.toLinearMap ∘ₗ y ∘ₗ (L.h i al P).toLinearMap) := fun y => LinearMap.ext fun v => by
    change (L.h (i + 1) be P).symm (r _) = (L.h (i + 1) be P).symm (r ((L.h (i + 1) be P) ((L.h (i + 1) be P).symm _)))
    rw [LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨T, hT⟩ := exists_move hc hc' hr.1 hg x
  refine xiAt_change hP1 hL hi al be P (LinearMap.llcomp X.E _ _ _ r.toLinearMap) (fun z => forall₂_congr fun v _ => ?_)
    (fun y => ?_) T hT (characterArgument_first_parabolic_shift hc hc' hr.1.1 x)
  · have := jat_le _ _ _ hk ((L.h (i + 1) be P).symm (z (L.h i al P v)))
    rw [← this]
    exact (LinearMap.congr_fun (hmove z) v) ▸ Iff.rfl
  · rw [← hdet, ← DatumLaw.phiAt_target Ch sel mu cst cst.sharp (by omega) P hk, ← hmove]
    rfl
end

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
open GlobalTheory GlobalTheory.UnfoldTwoSided
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ}

private theorem xiAt_right (hP1 : ∀ P : rowSG Pr sel mu, IndefiniteRowSideFullHecke.SourceLatticeInvariance.DegOneUnram P.1) (hL : L.Ok Ch sel mu cst G m2) {i : ℕ} (hi : i < m2)
    (al : L.β i) (be : L.β (i + 1)) (P : rowSG Pr sel mu) {r : AutY X R i} {g : Sp X.E (R.N i) ≃ₗ[X.E] Sp X.E (R.N i)}
    (hr : r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp i P.1) (L.h i al P))
    (hg : ∀ x, r (Loc.inX X.E (R.N i) (cOf R i) x) = Loc.inX X.E (R.N i) (cOf R i) (g x))
    (x : HomE X.E (R.N i) (R.N (i + 1))) :
    XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) (x ∘ₗ g.toLinearMap) *
        muAt Ch sel mu cst i P ((LinearEquiv.det g : X.Eˣ) : X.E) =
      chiInv Ch sel mu cst i P (L.h i al P) r * XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) x := by
  have hm := hL.hm
  have hc : 1 ≤ cOf R (i + 1) := by unfold cOf; omega
  have hc' : cOf R i = cOf R (i + 1) + 1 := by unfold cOf; omega
  have hk := conj_mem hr
  have hdet : LinearEquiv.det ((L.h i al P)⁻¹ * r * L.h i al P) = LinearEquiv.det g := by
    rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm, det_first_parabolic_eq_det_block hr.1.1 hg]
  have hmove : ∀ v, L.h i al P (((L.h i al P)⁻¹ * r * L.h i al P) v) = r (L.h i al P v) := fun v =>
    LinearEquiv.apply_symm_apply _ _
  obtain ⟨T, hT⟩ := exists_move_right hc hc' hr.1 hg x
  refine xiAt_change hP1 hL hi al be P (LinearMap.lcomp X.E _ r.toLinearMap) (fun z => ⟨fun hz v hv => ?_, fun hz v hv => ?_⟩)
    (fun y => ?_) T hT (chArg_right hc hc' hr.1.1 x)
  · obtain ⟨w, rfl⟩ := ((L.h i al P)⁻¹ * r * L.h i al P).surjective v
    rw [hmove]
    exact hz w ((jat_le _ _ _ hk w).1 hv)
  · have := hz _ ((jat_le _ _ _ hk v).2 hv)
    rwa [hmove] at this
  · rw [← hdet, ← DatumLaw.phiAt_source Ch sel mu cst cst.sharp (by omega) P hk]
    congr 2
    exact LinearMap.ext fun v => congrArg (fun w => (L.h (i + 1) be P).symm (y w)) (hmove v).symm
end

end XiEntryProof
end

open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep GlobalTheory.TopLaw
noncomputable section
open GlobalTheory GlobalTheory.MatLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
theorem solution {u : Pr.Word} (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hL : L.Ok Ch sel mu cst G m2) {i : ℕ} (hi : i < m2)
    {al : L.β i} {be : L.β (i + 1)} {γ : UF X.E (R.N i)} {γ' : UF X.E (R.N (i + 1))} {p q : ChPt (R := R) sel mu u i}
    {p' q' : ChPt (R := R) sel mu u (i + 1)}
    {κ : GLQ X.E (R.N i) (rowSG Pr sel mu)} {κ' : GLQ X.E (R.N (i + 1)) (rowSG Pr sel mu)} {a a' : rowSG Pr sel mu → X.Kˣ}
    (hκ : ∀ P, frsF sel mu q P = γ.1 * (frsF sel mu p P * ((κ P)⁻¹).1))
    (hκ' : ∀ P, frsF sel mu q' P = γ'.1 * (frsF sel mu p' P * ((κ' P)⁻¹).1))
    (ha : ∀ P, LevAt (L.levG i al) (L.levQ i al) P (κ P) (a P))
    (ha' : ∀ P, LevAt (L.levG (i + 1) be) (L.levQ (i + 1) be) P (κ' P) (a' P)) (x : HomE X.E (R.N i) (R.N (i + 1)))
    (e0 : phiT X.K q.deco.1 q'.deco.1 (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) = phiT X.K p.deco.1 p'.deco.1 x) :
    XiEntry Ch sel mu cst L i al be q q' (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) *
        ∏ P : rowSG Pr sel mu, (rhoS Ch sel mu i P ((LinearEquiv.det (κ⁻¹ P).1 : X.Eˣ) : X.E) *
          rhoT Ch sel mu i P ((LinearEquiv.det (κ'⁻¹ P).1 : X.Eˣ) : X.E)) =
      (((∏ P, a' P) * (∏ P, a P)⁻¹ : X.Kˣ) : X.K) * XiEntry Ch sel mu cst L i al be p p' x := by
  have hP1 := fun P : rowSG Pr sel mu => UnfoldTwoSided.degOne_bad hX hPr hsel P
  unfold XiEntry
  rw [e0, mul_assoc, mul_left_comm _ (phiT _ _ _ _), ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    Units.coe_prod, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun P _ => ?_)
  have e1 : inFr (frsF sel mu q P) (frsF sel mu q' P) (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) =
      (κ' P).1.toLinearMap ∘ₗ (inFr (frsF sel mu p P) (frsF sel mu p' P) x ∘ₗ ((κ P)⁻¹).1.toLinearMap) := by
    rw [hκ, hκ']
    refine LinearMap.ext fun w => ?_
    show (κ' P).1 ((frsF sel mu p' P).symm (γ'.1.symm (γ'.1 (x (γ.1.symm (γ.1 (frsF sel mu p P (((κ P)⁻¹).1 w)))))))) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨r, hr, hrx, hc⟩ := GlobalTheory.MatLaw.exists_lift hX hPr hL (GlobalTheory.TopLaw.LevAt.inv (ha P))
  obtain ⟨r', hr', hrx', hc'⟩ := GlobalTheory.MatLaw.exists_lift hX hPr hL (ha' P)
  have h1 := XiEntryProof.xiAt_right hP1 hL hi al be P hr hrx (inFr (frsF sel mu p P) (frsF sel mu p' P) x)
  have h2 := XiEntryProof.xiAt_left hP1 hL hi al be P hr' hrx'
    (inFr (frsF sel mu p P) (frsF sel mu p' P) x ∘ₗ ((κ P)⁻¹).1.toLinearMap)
  rw [muAt_det, ← hc] at h1
  rw [muAt_det, ← hc'] at h2
  rw [e1, Pi.inv_apply, Pi.inv_apply, rhoT_inv, mul_comm (rhoS _ _ _ _ _ _), ← mul_assoc, h2, mul_assoc, h1, Units.val_mul, mul_assoc]
