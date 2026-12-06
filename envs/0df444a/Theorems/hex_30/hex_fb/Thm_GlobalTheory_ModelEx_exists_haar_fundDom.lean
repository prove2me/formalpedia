-- Prove2me | Theorems.hex_30.hex_fb.Thm_GlobalTheory_ModelEx_exists_haar_fundDom
-- name    : GlobalTheory.ModelEx.exists_haar_fundDom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:58:38.388557+00:00
-- url     : https://prove2.me/theorems/30fbf4fd-b35d-5343-9342-7ded411ef9e6
-- title:
--   Model Ex: exists haar fund Dom
-- statement:
--   The Model Ex construction uses the exists haar fund Dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodSchrodingerModel.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodSchrodingerModel.lean#L17-L26

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cb.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxCoordinatesTensorHermitian
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePlaceVacuumAnyDarbouxCoordinatesStatement
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_fd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopologyStatement
import Definitions.hex_fd.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyRationalUnitaryStatement
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ModelEx

theorem GlobalTheory.ModelEx.exists_haar_fundDom : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E), ∃ (μ : MeasureTheory.Measure (UA σ J)) (𝓕 : Set (UA σ J)),
      μ.IsHaarMeasure ∧ MeasureTheory.IsFundamentalDomain (ratU σ J) 𝓕 μ := by sorry
