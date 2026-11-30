-- Prove2me | Theorems.hex_0a.hex_15.Thm_GlobalTheory_LevelChars_LevTriv_infIdele_mem
-- name    : GlobalTheory.LevelChars.LevTriv.infIdele_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:29:35.057142+00:00
-- url     : https://prove2.me/theorems/0a15e0ce-bc52-5368-979a-a5ea7b4a295d
-- title:
--   Lev Triv: inf Idele mem
-- statement:
--   The Lev Triv construction uses the inf Idele mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharTrivialOnCongruenceUnitIdeles.lean#L117-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharTrivialOnCongruenceUnitIdeles.lean#L117-L122

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_a1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteChars
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenConnectedComponentOfOneInf
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_58.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharTrivialOnCongruenceUnitIdeles
import Theorems.hex_3e.hex_4e.Thm_ReciprocityTheory_Neutral_Bridge_HCFR_infIdele_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Filter Topology
open GlobalTheory GlobalTheory.LevelChars GlobalTheory.LevelChars.LevTriv
open Neutral.B1 Formalism.L2.Host
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.LevelChars.LevTriv.infIdele_mem (S : Set (HeightOneSpectrum (𝓞 L))) (N : ℕ) (x : (InfiniteAdeleRing L)ˣ) :
    GlobalTheory.HeckeSplit.infIdele L x ∈ GlobalTheory.LevelChars.levSub L S N := by sorry
