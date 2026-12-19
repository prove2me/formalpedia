-- Prove2me | Theorems.hex_32.hex_33.Thm_GlobalTheory_KA_UnivNorm_exists_open_ker
-- name    : GlobalTheory.KA.UnivNorm.exists_open_ker
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T13:15:26.526658+00:00
-- url     : https://prove2.me/theorems/3233ba1e-a760-5f17-b2b7-bc123c642fbb
-- title:
--   Univ Norm: exists open ker
-- statement:
--   The Univ Norm construction uses the exists open ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnivNormUnramOfOrderOf.lean#L36-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnivNormUnramOfOrderOf.lean#L36-L104

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_dc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixed
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
import Definitions.hex_1d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnivNormUnramOfOrderOf
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c8.hex_85.Thm_GlobalTheory_Mem_ThetaClosed_exists_open_ker
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.KA GlobalTheory.KA.UnivNorm

theorem GlobalTheory.KA.UnivNorm.exists_open_ker {Γ : Type} [Group Γ] [TopologicalSpace Γ] {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
    (M : Γ →* Matrix n n (Qbar l)) (hcop : ∀ U : Subgroup Γ, U.Normal → IsOpen (U : Set Γ) → U.index.Coprime l)
    (hc : ∀ i k, Continuous fun s => M s i k) (h1 : ∀ s, Bd 1 (M s)) :
    ∃ N : Subgroup Γ, N.Normal ∧ IsOpen (N : Set Γ) ∧ ∀ s ∈ N, M s = 1 := by sorry
