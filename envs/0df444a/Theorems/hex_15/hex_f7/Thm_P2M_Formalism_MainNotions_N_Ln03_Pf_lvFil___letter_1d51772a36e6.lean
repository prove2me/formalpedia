-- Prove2me | Theorems.hex_15.hex_f7.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil___letter_1d51772a36e6
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil___letter_1d51772a36e6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:14:46.006547+00:00
-- url     : https://prove2.me/theorems/15f7c95f-e002-4faf-a471-b61ec75ff672
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf lv Fil   letter 1d51772a36e6: P2 M Formalism Main Notions N Ln03 Pf lv Fil   letter 1d51772a36e6
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf lv Fil   letter 1d51772a36e6 construction uses the P2 M Formalism Main Notions N Ln03 Pf lv Fil   letter 1d51772a36e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvFil.lean#L187-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvFil.lean#L187-L194

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_64.hex_58.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvFil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    {W : LocWach PD LL O v n} {T : LocLat G Qp LL O} {c : ZMod n}

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil___letter_1d51772a36e6 (i : ZMod n) {x : T.V ⊗[Qp] B} (hx : x ∈ DcrisL PD T.ρ (W.emb i)) :
    φVB PD (LL := LL) (V := T.V) x ∈ DcrisL PD T.ρ (W.emb (i + 1)) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«lvFil_φ_letter» := P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil___letter_1d51772a36e6
