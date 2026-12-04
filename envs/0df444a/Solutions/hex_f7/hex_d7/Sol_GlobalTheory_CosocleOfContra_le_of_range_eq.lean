-- Prove2me | solution 1 for GlobalTheory.CosocleOfContra.le_of_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:08:56.245277+00:00
-- url     : https://prove2.me/submissions/ca917084-502a-4f21-aa68-2676332af9f2

import Definitions.hex_45.hex_c7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsDataDualGL_f447bb131475bfa6
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_ee.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelCharacterAtConjugateSplitPlace
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrable
import Definitions.hex_06.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmoothDualNeZeroAtVector
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_2e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContraMapInjective
import Theorems.hex_cd.hex_3e.Thm_GlobalTheory_CosocleOfContra_isSmooth_quot
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_bb.hex_af.Thm_GlobalTheory_SmoothForm_exists_smooth_form_ne_zero
import Theorems.hex_37.hex_92.Thm_GlobalTheory_SqIntUnit_compactOpen_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.CosocleOfContra
open ProjLine
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin N) k) V}
namespace GlobalTheory.CosocleOfContra
theorem _root_.solution (hπ : IsSmooth π) {S S' : Subrepresentation π}
    (h : (GlobalTheory.ContraRefl.contraMap (quotMk S)).range = (GlobalTheory.ContraRefl.contraMap (quotMk S')).range) : S ≤ S' := by
  intro v hv
  by_contra hv'
  have hy : S'.toSubmodule.mkQ v ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨l, hl, hlv⟩ := GlobalTheory.SmoothForm.exists_smooth_form_ne_zero _ _ (quot S') (GlobalTheory.SqIntUnit.compactOpen_basis k N)
    (isSmooth_quot hπ S') _ hy
  have hm : GlobalTheory.ContraRefl.contraMap (quotMk S') ⟨l, hl⟩ ∈ (GlobalTheory.ContraRefl.contraMap (quotMk S)).range :=
    h ▸ ⟨⟨l, hl⟩, rfl⟩
  obtain ⟨m, hm⟩ := hm
  have h1 : (m : Module.Dual ℂ (V ⧸ S.toSubmodule)) (quotMk S v) = l (quotMk S' v) :=
    congrArg (fun u : smoothPart π.dual => (u : Module.Dual ℂ V) v) hm
  have h2 : (quotMk S) v = 0 := (Submodule.Quotient.mk_eq_zero _).2 hv
  rw [h2, map_zero] at h1
  exact hlv h1.symm
end GlobalTheory.CosocleOfContra
