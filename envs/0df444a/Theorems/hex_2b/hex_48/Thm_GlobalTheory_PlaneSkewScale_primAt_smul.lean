-- Prove2me | Theorems.hex_2b.hex_48.Thm_GlobalTheory_PlaneSkewScale_primAt_smul
-- name    : GlobalTheory.PlaneSkewScale.primAt_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:54:01.545566+00:00
-- url     : https://prove2.me/theorems/2b48fa91-c278-5341-8c50-a17edc2de0bb
-- title:
--   Plane Skew Scale: prim At smul
-- statement:
--   The Plane Skew Scale construction uses the prim At smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescalePrimitiveInLatticeAtSplitPrimes.lean#L111-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescalePrimitiveInLatticeAtSplitPrimes.lean#L111-L123

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_e2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraLast
import Definitions.hex_e4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescalePrimitiveInLatticeAtSplitPrimes
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewScale
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.PlaneSkewScale.primAt_smul {w : HeightOneSpectrum (𝓞 E)} {n : ℕ} {L : Submodule (𝓞 E) (Fin n → E)} {x : Fin n → E}
    {c s₀ : E} (hc : c ≠ 0) (hs₀ : s₀ • x ∈ L) (hmax : ∀ s : E, s • x ∈ L → w.valuation E s ≤ w.valuation E s₀)
    (he : w.valuation E c = w.valuation E s₀) : PrimAt w L (c • x) := by sorry
