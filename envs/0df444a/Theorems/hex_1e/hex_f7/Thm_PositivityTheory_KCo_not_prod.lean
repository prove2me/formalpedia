-- Prove2me | Theorems.hex_1e.hex_f7.Thm_PositivityTheory_KCo_not_prod
-- name    : PositivityTheory.KCo.not_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:01:01.792833+00:00
-- url     : https://prove2.me/theorems/1ef7fef6-f014-5daf-ae87-a9e22106ac83
-- title:
--   KCo: not prod
-- statement:
--   The KCo construction uses the not prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/ContinuousFinId.lean#L149-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/ContinuousFinId.lean#L149-L196

import Definitions.hex_7a.hex_cb.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfFree
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_b2.hex_99.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ContinuousFinId
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Filter Topology
open Formalism.L2.Host (IsUnitAt atFin)
open Neutral.B1 (Ideles localIdele)
open scoped Pointwise TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.KCo.not_prod [IsGalois ℚ E] (h : IsCMExt F E σ) {v : Pl F} (hv : SplitsFully E v) (P : Ideal (𝓞 E)) [P.IsMaximal]
    [P.LiesOver v.asIdeal] (π : 𝓞 E) (hπ : π ∈ P) (h0 : π ≠ 0) (honly : ∀ Q : Ideal (𝓞 E), Q.IsPrime → π ∈ Q → Q = P)
    (τ : ∀ w : InfinitePlace F, EmbOver E w) (m : InfinitePlace F → ℤ) (hm : ∀ w, 0 < m w) :
    ∏ w, ((τ w).1 π / ‖(τ w).1 π‖) ^ m w ≠ 1 := by sorry
