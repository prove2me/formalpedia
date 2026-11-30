-- Prove2me | Theorems.hex_1d.hex_30.Thm_GroundTheory_Global_KummerIndex_card_add_one_eq
-- name    : GroundTheory.Global.KummerIndex.card_add_one_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:45:54.488015+00:00
-- url     : https://prove2.me/theorems/1d30d675-b478-5b80-a16e-598998baa5b6
-- title:
--   Kummer Index: card add one eq
-- statement:
--   The Kummer Index construction uses the card add one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma.lean#L90-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma.lean#L90-L134

import Mathlib
import Definitions.hex_12.hex_11.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerKernel
import Definitions.hex_68.hex_e6.Def_GroundTheory_GlobalFields_ExistenceTheorem_IndexRangePowMonoidHomAdicCompletionMulNorm
import Definitions.hex_12.hex_c7.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh IdeleGroup
open GroundTheory.Global.KummerIndex
variable {K : Type*} [Field K] [NumberField K] {p : ℕ}
universe u
variable {K : Type u} [Field K] [NumberField K] [Fact p.Prime] [HasEnoughRootsOfUnity K p]

theorem GroundTheory.Global.KummerIndex.card_add_one_eq (S T : Finset (HeightOneSpectrum (𝓞 K))) {a : Kˣ}
    (ha : a ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (hap : a ∉ unitsPow K p)
    (haT : ∀ v ∈ T, a ∈ unitsPowIn K p (v.adicCompletion K))
    (hidx : (unitsPowAt p T).relIndex ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) = p ^ T.card)
    (hker : ∀ x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, x ∈ unitsPowAt p T →
      x ∈ radicalGroup K p a) :
    T.card + 1 = S.card + Fintype.card (InfinitePlace K) := by sorry
