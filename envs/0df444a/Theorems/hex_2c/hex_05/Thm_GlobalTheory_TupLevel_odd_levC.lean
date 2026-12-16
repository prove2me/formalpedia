-- Prove2me | Theorems.hex_2c.hex_05.Thm_GlobalTheory_TupLevel_odd_levC
-- name    : GlobalTheory.TupLevel.odd_levC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:06:16.972097+00:00
-- url     : https://prove2.me/theorems/2c05565b-351a-5279-9d60-288f568c2c51
-- title:
--   Tup Level: odd lev C
-- statement:
--   The Tup Level construction uses the odd lev C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TupleLevelPosOddBadPrimesPrimeToLevel.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TupleLevelPosOddBadPrimesPrimeToLevel.lean#L34-L43

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeBadPrimesLevelsHypothesesProof
import Definitions.hex_10.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleLevelPosOddBadPrimesPrimeToLevel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TupLevel

theorem GlobalTheory.TupLevel.odd_levC {X : Formalism.L2.Col.Fields} {Pr : Formalism.L2.Col.Primes X}
    {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
    (hX : X.Ok) (hPr : Pr.Ok) (cst : Formalism.L2.Col.LocCst X (Formalism.L2.Col.rowSG Pr sel mu)) (u : Pr.Word)
    (h2 : ∀ P ∈ Formalism.L2.Col.Sall sel mu u, (2 : 𝓞 X.E) ∉ P.asIdeal) : Odd (levC sel mu cst u) := by sorry
