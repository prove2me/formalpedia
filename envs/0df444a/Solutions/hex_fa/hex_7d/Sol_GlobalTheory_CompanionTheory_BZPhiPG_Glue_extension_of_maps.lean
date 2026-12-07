-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Glue.extension_of_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:48.552852+00:00
-- url     : https://prove2.me/submissions/4afdb38e-a0ac-437c-93fa-d6606859b63a

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_39.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveIntertwinerQuotientEquiv
import Definitions.hex_f9.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveIntertwinerSubrepEquiv
import Definitions.hex_aa.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetClosedOpenSequence
import Theorems.hex_e5.hex_85.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Glue_exists_factor
import Theorems.hex_8c.hex_c5.Thm_CrisRestriction_Bridge_CrisIncl_CrisRestrictionLemmas_exists_factor
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_4a.hex_8d.Thm_GlobalTheory_CompanionTheory_BZRes_KerQuot_exists_subQuot_top_ker_equiv
import Theorems.hex_f1.hex_d1.Thm_GlobalTheory_CompanionTheory_BZRes_subQuot_bot_equiv_of_bijective
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_db.hex_90.Thm_GlobalTheory_IwahoriInj_exists_factor
import Theorems.hex_1c.hex_68.Thm_GlobalTheory_JHMult_exists_factor
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_30.hex_99.Thm_GlobalTheory_Mem_SignatureFactor_exists_factor
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_90.hex_91.Thm_GlobalTheory_RestrMeas_IsRestrGroup_exists_factor
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Glue
open GlobalTheory.CompanionTheory.TwistedAverage GlobalTheory.CompanionTheory.PRep.JacExact
namespace GlobalTheory.CompanionTheory.BZPhiPG.Glue
theorem _root_.solution {M Y VC VO AC AO : Type} [Group M] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup VC] [Module ℂ VC]
    [AddCommGroup VO] [Module ℂ VO] [AddCommGroup AC] [Module ℂ AC] [AddCommGroup AO] [Module ℂ AO]
    (ρ : Representation ℂ M Y) (πC : Representation ℂ M VC) (πO : Representation ℂ M VO)
    (aC : Representation ℂ M AC) (aO : Representation ℂ M AO)
    (jC : VC →ₗ[ℂ] AC) (jO : VO →ₗ[ℂ] AO) (hjC : Function.Injective jC) (hjO : Function.Injective jO)
    (hjCe : ∀ m v, jC (πC m v) = aC m (jC v)) (hjOe : ∀ m v, jO (πO m v) = aO m (jO v))
    (EC : Y →ₗ[ℂ] AC) (EO : Y →ₗ[ℂ] AO)
    (ECi : ∀ m y, EC (ρ m y) = aC m (EC y)) (EOi : ∀ m y, EO (ρ m y) = aO m (EO y))
    (hCmem : ∀ y, ∃ v, jC v = EC y) (hConto : ∀ v, ∃ y, EC y = jC v)
    (h1 : ∀ y, EC y = 0 → ∃ v, jO v = EO y) (h2 : ∀ y, EC y = 0 → EO y = 0 → y = 0)
    (h3 : ∀ v, ∃ y, EC y = 0 ∧ EO y = jO v) :
    ∃ S : Subrepresentation ρ, Nonempty ((subQuot S ⊥).Equiv πO) ∧ Nonempty ((subQuot ⊤ S).Equiv πC) := by
  obtain ⟨ΦC, hΦC⟩ := exists_factor jC hjC EC hCmem
  let R : ρ.IntertwiningMap πC := ⟨ΦC, fun m => LinearMap.ext fun y => by
    apply hjC
    show jC (ΦC (ρ m y)) = jC (πC m (ΦC y))
    rw [hΦC, hjCe, hΦC, ECi]⟩
  have hRs : Function.Surjective R := fun v => by
    obtain ⟨y, hy⟩ := hConto v
    refine ⟨y, hjC ?_⟩
    show jC (ΦC y) = jC v
    rw [hΦC, hy]
  obtain ⟨S, hS, hq⟩ := GlobalTheory.CompanionTheory.BZRes.KerQuot.exists_subQuot_top_ker_equiv ρ πC R hRs
  have memS : ∀ y, y ∈ S.toSubmodule ↔ EC y = 0 := by
    intro y
    rw [hS, LinearMap.mem_ker]
    constructor
    · intro h
      have h' : ΦC y = 0 := h
      rw [← hΦC, h', map_zero]
    · intro h
      refine hjC ?_
      show jC (ΦC y) = jC 0
      rw [hΦC, h, map_zero]
  obtain ⟨Ψ, hΨ⟩ := exists_factor jO hjO (EO ∘ₗ S.toSubmodule.subtype)
    (fun y => h1 y.1 ((memS _).1 y.2))
  refine ⟨S, GlobalTheory.CompanionTheory.BZRes.subQuot_bot_equiv_of_bijective ρ πO S Ψ ⟨?_, ?_⟩ ?_, hq⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨y, hy⟩ h0
    have hO : EO y = 0 := by
      have := hΨ ⟨y, hy⟩
      rw [h0, map_zero] at this
      exact this.symm
    exact Subtype.ext (h2 y ((memS _).1 hy) hO)
  · intro v
    obtain ⟨y, hy, he⟩ := h3 v
    refine ⟨⟨y, (memS _).2 hy⟩, hjO ?_⟩
    rw [hΨ]
    exact he
  · intro m v
    apply hjO
    rw [hΨ, hjOe, hΨ]
    exact EOi m v.1
end GlobalTheory.CompanionTheory.BZPhiPG.Glue
