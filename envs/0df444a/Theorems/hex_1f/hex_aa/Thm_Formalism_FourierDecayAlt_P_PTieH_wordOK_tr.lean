-- Prove2me | Theorems.hex_1f.hex_aa.Thm_Formalism_FourierDecayAlt_P_PTieH_wordOK_tr
-- name    : Formalism.FourierDecayAlt.P.PTieH.wordOK_tr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:47:06.447033+00:00
-- url     : https://prove2.me/theorems/1faa0fca-94d0-5ec0-81b4-eb42475f82cd
-- title:
--   PTie H: word OK tr
-- statement:
--   The PTie H construction uses the word OK tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtieLevTransportHerOf.lean#L90-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtieLevTransportHerOf.lean#L90-L106

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PTieB Formalism.FourierDecayAlt.P.PTieL

theorem Formalism.FourierDecayAlt.P.PTieH.wordOK_tr {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Mx P.k P.r → (Wp →L[ℂ] Wp)}
    {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)} {X : ActualOps P.k P.r z z' π π'} {μ : Measure (Mt P.k P.r)}
    {L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r} {st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))} {l0 j : ℕ}
    {zj zj' : Fin (2 * (P.r - j) + P.k + 1) → ℂ} {πj : Mx P.k (P.r - j) → (Wp →L[ℂ] Wp)}
    {πj' : Mx P.k (P.r - j) → (Wq →L[ℂ] Wq)} {Xj : ActualOps (JC.parLev P j).k (JC.parLev P j).r zj zj' πj πj'}
    {μj : Measure (Mt P.k (P.r - j))} {Lj : R.LevelData (Pr (RadSp P.k (P.r - j) zj zj' πj πj')) (P.r - j)}
    {stj : Fr.Start (Pr (RadSp P.k (P.r - j) zj zj' πj πj'))}
    (hD : IsData P z z' π π' X μ L st l0) (hDj : IsData (JC.parLev P j) zj zj' πj πj' Xj μj Lj stj l0)
    {S : Type} [Fintype S] [DecidableEq S] {w : List (Wd.Letter ℂ S)} (hw : WordOK P z z' π π' st l0 w) :
    WordOK (JC.parLev P j) zj zj' πj πj' stj l0 w := by sorry
