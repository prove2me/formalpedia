-- Prove2me | Theorems.hex_05.hex_46.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_odd_gen
-- name    : Formalism.L2.Th1.D.OrbitCoverLemmas.odd_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:42:32.468395+00:00
-- url     : https://prove2.me/theorems/0546c2cc-473b-52c7-84e6-462f2020f420
-- title:
--   Orbit Cover Lemmas: odd gen
-- statement:
--   The Orbit Cover Lemmas construction uses the odd gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/GramMatrixExists.lean#L14-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/GramMatrixExists.lean#L14-L61

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_81.hex_5c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_GramExists
import Definitions.hex_6f.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NormLeInvOfLtOne
import Definitions.hex_55.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_GramMatrixExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 UnrOK)
open Formalism.L2.Th1.D.OrbitCoverLemmas

theorem Formalism.L2.Th1.D.OrbitCoverLemmas.odd_gen {K : Type} [Field K] {l : ℕ} (hl : 2 ≤ l) {ι : Type} [Fintype ι]
    (M : ι → ι → K) (e : K) (w : ι → K) (h : ∀ r, e * w r = ∑ r', M r' r * w r') :
    MvPowerSeries.subst (fun x : Bool × ι => if x.1 = true then
        PowerSeries.subst (∑ r, MvPowerSeries.C (M x.2 r) * at1 (true, r) (lgF K l)) (expF K l)
        else (MvPowerSeries.X x : MvPowerSeries (Bool × ι) K))
        (∑ r, MvPowerSeries.C (w r) * at1 (true, r) (lgF K l)) =
      MvPowerSeries.C e * ∑ r, MvPowerSeries.C (w r) * at1 (true, r) (lgF K l) := by sorry
