-- Prove2me | Theorems.hex_0d.hex_17.Thm_Formalism_L2_Col_heckeI_comm_heckeD
-- name    : Formalism.L2.Col.heckeI_comm_heckeD
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:00:04.384288+00:00
-- url     : https://prove2.me/theorems/0d17c14a-84ba-5d37-ba0e-9dad5d6806ce
-- title:
--   Col: hecke I comm hecke D
-- statement:
--   The Col construction uses the hecke I comm hecke D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L291-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L291-L321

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

theorem Formalism.L2.Col.heckeI_comm_heckeD (c : DecoPts S E n ST SG) {P Q : HeightOneSpectrum (𝓞 E)} (hP : conjPrime₂ P = P)
    (hPQ : P ≠ Q) (hPQ' : P ≠ conjPrime₂ Q) (hST : ∀ R : ST, R.1 ≠ P) (hSG : ∀ w : SG, w.1 ≠ P)
    (hSTQ : ∀ R : ST, R.1 ≠ Q ∧ R.1 ≠ conjPrime₂ Q) (hSGQ : ∀ w : SG, w.1 ≠ Q ∧ w.1 ≠ conjPrime₂ Q) (s : List ℕ) (i : ℕ) :
    Commute (heckeI c P.asIdeal s).op (heckeD c Q.asIdeal i).op := by sorry
