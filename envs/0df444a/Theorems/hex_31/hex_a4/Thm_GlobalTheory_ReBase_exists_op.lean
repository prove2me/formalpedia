-- Prove2me | Theorems.hex_31.hex_a4.Thm_GlobalTheory_ReBase_exists_op
-- name    : GlobalTheory.ReBase.exists_op
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:44:01.479413+00:00
-- url     : https://prove2.me/theorems/31a405bd-5728-5ada-b998-149e305147a9
-- title:
--   Re Base: exists op
-- statement:
--   The Re Base construction uses the exists op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseReal.lean#L195-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseReal.lean#L195-L242

import Mathlib
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMapsRelevantSpace
import Definitions.hex_84.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryEquiv
import Definitions.hex_22.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryUnique
import Definitions.hex_c2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryCompat
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilModelLineActionExists
import Definitions.hex_14.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelAction
import Definitions.hex_32.hex_d1.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseReal
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5c.hex_50.Thm_GlobalTheory_HeckeParts_SphAt_exists_op
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ReBase
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.MajTransport
variable {n d : ℕ} {X Y : Spc F E n} {W Z : Spc F E d}
open GlobalTheory.RealConjFac

theorem GlobalTheory.ReBase.exists_op {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {χX χW : Chr F E} {om : Rep σ X W} (hψ : IsStd ψ)
    (hw : M.IsWeil ψ χX χW om) {g : UA σ X.J} (hg : g ∈ UAt σ X (evI F)) {h : UA σ W.J} (hh : h ∈ UAt σ W (evI F)) :
    ∃ T : SInf F (Fin n × Fin d) ≃ₗ[ℂ] SInf F (Fin n × Fin d), Continuous T ∧
      (∀ f : SInf F (Fin n × Fin d), Acts (evI F) (om (g, h)) f (T f)) ∧
      ∀ f : SInf F (Fin n × Fin d), Acts (evI F) (om (g⁻¹, h⁻¹)) f (T.symm f) := by sorry
