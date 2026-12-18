-- Prove2me | Theorems.hex_2a.hex_f6.Thm_GlobalTheory_CokerProj_projective_coker_descends
-- name    : GlobalTheory.CokerProj.projective_coker_descends
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:56:09.711031+00:00
-- url     : https://prove2.me/theorems/2af6a7a3-1839-55d9-93e3-93023c387c6a
-- title:
--   Coker Proj: projective coker descends
-- statement:
--   The Coker Proj construction uses the projective coker descends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBaseChangeIff.lean#L107-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBaseChangeIff.lean#L107-L131

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_0e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeIff
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CokerProj

theorem GlobalTheory.CokerProj.projective_coker_descends (B : Type) [CommRing B] (m₁ r₁ : ℕ)
    (R₁ : Matrix (Fin m₁) (Fin r₁) B) (a : B)
    (h : Module.Projective (B ⧸ Ideal.span {a}) ((B ⧸ Ideal.span {a}) ⊗[B]
      ((Fin m₁ → B) ⧸ LinearMap.range (Matrix.mulVecLin R₁)))) :
    ∃ T : Set B, T.Finite ∧ ∀ (A' : Type) [CommRing A'] (g : A' →+* B), Function.Injective g →
      T ⊆ Set.range g → ∀ (R₁' : Matrix (Fin m₁) (Fin r₁) A') (a' : A'), R₁'.map g = R₁ →
      g a' = a → Module.Projective (A' ⧸ Ideal.span {a'}) ((A' ⧸ Ideal.span {a'}) ⊗[A']
        ((Fin m₁ → A') ⧸ LinearMap.range (Matrix.mulVecLin R₁'))) := by sorry
