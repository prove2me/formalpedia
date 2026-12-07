-- Prove2me | solution 2 for GlobalTheory.UnfoldTwoSided.xiAt_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:20:17.149577+00:00
-- url     : https://prove2.me/submissions/c825af3e-f666-43ff-b033-25588a471825

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Theorems.hex_89.hex_1e.Thm_GlobalTheory_UnfoldTwoSided_chArg_right
import Theorems.hex_aa.hex_db.Thm_GlobalTheory_UnfoldTwoSided_exists_move_right
import Theorems.hex_da.hex_7b.Thm_GlobalTheory_UnfoldTwoSided_xiAt_change
import Theorems.hex_70.hex_96.Thm_GlobalTheory_UnfoldTwoSided_conj_mem
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_DatumLaw_phiAt_source
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_79.hex_5b.Thm_GlobalTheory_UnfoldLaw_det_first_parabolic_eq_det_block
import Theorems.hex_08.hex_d9.Thm_GlobalTheory_UnfoldLaw_jat_le
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
noncomputable section
open GlobalTheory GlobalTheory.UnfoldTwoSided
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ}
namespace GlobalTheory.UnfoldTwoSided
theorem _root_.solution (hP1 : ∀ P : rowSG Pr sel mu, IndefiniteRowSideFullHecke.SourceLatticeInvariance.DegOneUnram P.1) (hL : L.Ok Ch sel mu cst G m2) {i : ℕ} (hi : i < m2)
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
end GlobalTheory.UnfoldTwoSided
