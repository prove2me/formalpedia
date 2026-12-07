-- Prove2me | Theorems.hex_00.hex_b2.Thm_GlobalTheory_SplitHgtDbl_locMat_io
-- name    : GlobalTheory.SplitHgtDbl.locMat_io
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:17:25.902336+00:00
-- url     : https://prove2.me/theorems/00b2ba00-6d77-543c-8dfd-6dea6c5ee056
-- title:
--   Split Hgt Dbl: loc Mat io
-- statement:
--   The Split Hgt Dbl construction uses the loc Mat io property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingUnramifiedHeckeEigen.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingUnramifiedHeckeEigen.lean#L48-L56

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupIsoGLStatement
import Definitions.hex_57.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralKeepsDoublingDiagonalAdicCompletio
import Definitions.hex_f6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubledUnitaryChartSplitPlace
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasIwasawaDecompositionDoubledSplitPlace
import Definitions.hex_a6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormCmExtensionSplitPlaceEqZpow
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_47.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalPreservingInSiegelParabolicStatement
import Definitions.hex_51.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelParabolicModulusCharacterStatement
import Definitions.hex_39.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingUnramifiedHeckeEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.SplitHgtDbl

theorem GlobalTheory.SplitHgtDbl.locMat_io {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {B : Base F E} {n : ℕ} {X : Spc F E n} {X₂ : Spc F E (n + n)} {i : UA σ X.J × UA σ X.J →* UA σ X₂.J}
    {K₂ : Subgroup (UA σ X₂.J)} (hD : IsDbl B X X₂ i K₂) {v : Pl F} (t : E →ₐ[F] Fv F v) (b : GL (Fin n) (Fv F v))
    (g : UA σ X.J) :
    GlobalTheory.KSplit.locMat t (blkGL finSumFinEquiv (b, b)) (i (g, 1)) = blkGL finSumFinEquiv (GlobalTheory.KSplit.locMat t b g, 1) := by sorry
