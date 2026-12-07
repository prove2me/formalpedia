-- Prove2me | Theorems.hex_36.hex_cf.Thm_GlobalTheory_FullRankOnto_smallF_psi_Y0_mul
-- name    : GlobalTheory.FullRankOnto.smallF_psi_Y0_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:14:24.087032+00:00
-- url     : https://prove2.me/theorems/36cf9313-06c8-558a-b32e-ee07a3e6d9b0
-- title:
--   Full Rank Onto: small F psi Y0 mul
-- statement:
--   The Full Rank Onto construction uses the small F psi Y0 mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankZetaSurjective.lean#L167-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankZetaSurjective.lean#L167-L190

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaStdMaxParab
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.FullRankOnto
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
local notation "Yo" => GlobalTheory.FullRankCoinv.Y0 k n d
variable {ν : kˣ →* ℂˣ} {f : GL (Fin d) k → ℂ}
variable [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.FullRankOnto.smallF_psi_Y0_mul (hnd : n ≤ d) (hf : f ∈ GlobalTheory.FullRankCoinv.indSp k n d ν) {κ₀ : GL (Fin d) k}
    (h₀ : κ₀ ∈ KO k (Fin d)) : smallF (haarVol (KO k (Fin n))) ν (psi f) (Yo * κ₀.val) = f κ₀ := by sorry
