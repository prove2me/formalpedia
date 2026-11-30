-- Prove2me | Theorems.hex_30.hex_2b.Thm_GroundTheory_Global_FirstInequality_exists_places_index_map_powerSubgroup
-- name    : GroundTheory.Global.FirstInequality.exists_places_index_map_powerSubgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:45:54.567124+00:00
-- url     : https://prove2.me/theorems/302b4c7c-16ec-573a-9950-1e3e5d253035
-- title:
--   First Inequality: exists places index map power Subgroup
-- statement:
--   The First Inequality construction uses the exists places index map power Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma.lean#L136-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma.lean#L136-L180

import Mathlib
import Definitions.hex_12.hex_11.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerKernel
import Definitions.hex_68.hex_e6.Def_GroundTheory_GlobalFields_ExistenceTheorem_IndexRangePowMonoidHomAdicCompletionMulNorm
import Definitions.hex_12.hex_c7.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma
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
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh IdeleGroup
open GroundTheory.Global.KummerIndex
variable {K : Type*} [Field K] [NumberField K] {p : ℕ}
universe u
variable {K : Type u} [Field K] [NumberField K] [Fact p.Prime] [HasEnoughRootsOfUnity K p]

theorem GroundTheory.Global.FirstInequality.exists_places_index_map_powerSubgroup
    (hFI : FirstInequality.{u}) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hpS : ∀ v, (p : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hJ : (diagonal K).range ⊔ sIdeles (S : Set (HeightOneSpectrum (𝓞 K))) = ⊤)
    {a : Kˣ} (ha : a ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (hap : a ∉ unitsPow K p) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), Disjoint S T ∧
      T.card + 1 = S.card + Fintype.card (InfinitePlace K) ∧
      (∀ v ∈ T, a ∈ unitsPowIn K p (v.adicCompletion K)) ∧
      ((powerSubgroup p (S : Set (HeightOneSpectrum (𝓞 K))) (T : Set (HeightOneSpectrum (𝓞 K)))).map
        (IdeleClassGroup.mk K)).index = p := by sorry
