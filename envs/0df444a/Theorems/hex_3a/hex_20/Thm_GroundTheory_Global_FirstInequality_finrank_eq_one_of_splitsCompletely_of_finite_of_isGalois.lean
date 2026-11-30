-- Prove2me | Theorems.hex_3a.hex_20.Thm_GroundTheory_Global_FirstInequality_finrank_eq_one_of_splitsCompletely_of_finite_of_isGalois
-- name    : GroundTheory.Global.FirstInequality.finrank_eq_one_of_splitsCompletely_of_finite_of_isGalois
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:45:15.899136+00:00
-- url     : https://prove2.me/theorems/3a2036fb-24f0-52a0-896c-b7b5296a6b40
-- title:
--   First Inequality: finrank eq one of splits Completely of finite of is Galois
-- statement:
--   The First Inequality construction uses the finrank eq one of splits Completely of finite of is Galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Galois.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Galois.lean#L64-L69

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter Module AdeleBaseChange
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.FirstInequality.finrank_eq_one_of_splitsCompletely_of_finite_of_isGalois
    (hFI : FirstInequality.{u}) {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite)
    (h : ∀ v ∉ T, SplitsCompletely L v) :
    finrank K L = 1 := by sorry
