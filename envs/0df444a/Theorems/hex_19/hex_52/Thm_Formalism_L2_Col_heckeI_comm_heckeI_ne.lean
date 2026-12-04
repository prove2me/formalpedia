-- Prove2me | Theorems.hex_19.hex_52.Thm_Formalism_L2_Col_heckeI_comm_heckeI_ne
-- name    : Formalism.L2.Col.heckeI_comm_heckeI_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:59:58.701877+00:00
-- url     : https://prove2.me/theorems/1952809f-70d8-5beb-83d8-acf3e82abea0
-- title:
--   Col: hecke I comm hecke I ne
-- statement:
--   The Col construction uses the hecke I comm hecke I ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L323-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L323-L344

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}

theorem Formalism.L2.Col.heckeI_comm_heckeI_ne (c : DecoPts S E n ST SG) {P Q : HeightOneSpectrum (𝓞 E)} (hP : conjPrime₂ P = P)
    (hQ : conjPrime₂ Q = Q) (hPQ : P ≠ Q) (hST : ∀ R : ST, R.1 ≠ P) (hSG : ∀ w : SG, w.1 ≠ P)
    (hSTQ : ∀ R : ST, R.1 ≠ Q) (hSGQ : ∀ w : SG, w.1 ≠ Q) (s t : List ℕ) :
    Commute (heckeI c P.asIdeal s).op (heckeI c Q.asIdeal t).op := by sorry
