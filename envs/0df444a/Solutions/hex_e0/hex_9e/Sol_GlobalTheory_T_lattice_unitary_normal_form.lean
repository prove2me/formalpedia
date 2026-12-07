-- Prove2me | solution 1 for GlobalTheory.T.lattice_unitary_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:15:56.814849+00:00
-- url     : https://prove2.me/submissions/e260955d-cb34-46db-bf30-1e44b434b897

import Mathlib
import Definitions.hex_11.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalForm
import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_fe.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalFormStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ef.hex_25.Thm_GlobalTheory_ThKUTrCont_trHom_continuous
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J J' : Matrix (Fin n) (Fin n) E) (Φ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E ≃+* (InfinitePlace F → ℂ) × (E ⊗[F] Formalism.MainNotions.S.Af F)) (ε : InfinitePlace F → Fin n → Bool) (P : InfinitePlace F → (Matrix (Fin n) (Fin n) ℂ)ˣ) (L : Submodule (𝓞 E) (Fin n → E)) (hs : Submodule.span E (L : Set (Fin n → E)) = ⊤) (hfg : L.FG) (hU : ∀ x, GlobalTheory.ThKUTr.rawT Φ ε P (Formalism.UG.UPts σ J' (Formalism.MainNotions.S.Af F)) x ∈ UG (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA σ) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.incM F J)), Continuous (fun c : InfinitePlace F → ℂ => Φ.symm (c, 0)) → (∀ U ∈ nhds (0 : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E), ∃ N : ℕ, 1 ≤ N ∧ ∀ y ∈ Formalism.MainNotions.S.IntAf F E, Φ.symm (0, (N : E ⊗[F] Formalism.MainNotions.S.Af F) * y) ∈ U) → @Continuous _ _ (@instTopologicalSpaceProd _ _ _ (GlobalTheory.AutInhab.adelicBasis L hs hfg (Formalism.UG.UPts σ J' (Formalism.MainNotions.S.Af F))).topology) _ (GlobalTheory.ThKUTr.trHom σ J Φ ε P (Formalism.UG.UPts σ J' (Formalism.MainNotions.S.Af F)) hU) := by
  first | exact @GlobalTheory.ThKUTrCont.trHom_continuous | exact GlobalTheory.ThKUTrCont.trHom_continuous | (intros; apply GlobalTheory.ThKUTrCont.trHom_continuous <;> assumption)
end _root_.GlobalTheory.T
