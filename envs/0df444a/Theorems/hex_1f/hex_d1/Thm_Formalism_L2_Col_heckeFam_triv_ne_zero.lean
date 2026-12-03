-- Prove2me | Theorems.hex_1f.hex_d1.Thm_Formalism_L2_Col_heckeFam_triv_ne_zero
-- name    : Formalism.L2.Col.heckeFam_triv_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:00:08.285048+00:00
-- url     : https://prove2.me/theorems/1fd1cb1a-30d9-5de5-a1f4-f63c2f29b36f
-- title:
--   Col: hecke Fam triv ne zero
-- statement:
--   The Col construction uses the hecke Fam triv ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1337-L1350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1337-L1350

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.heckeFam_triv_ne_zero [NeZero n] (S0 : Set (HeightOneSpectrum (𝓞 E))) (P : LevOff ST SG S0) {i : ℕ}
    (hi : i ≤ n) :
    heckeFam (trivPts K E n ST SG) S0 (P, i) ≠ 0 := by sorry
