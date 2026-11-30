-- Prove2me | Theorems.hex_20.hex_c9.Thm_Formalism_L2_PairingIndexBounds_Ent_fockR_sum_left
-- name    : Formalism.L2.PairingIndexBounds.Ent.fockR_sum_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:29:52.650044+00:00
-- url     : https://prove2.me/theorems/20c94422-1f6b-4516-b679-671125d2d963
-- title:
--   Ent: fock R sum left
-- statement:
--   The Ent construction uses the fock R sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/FockRSmulLeft.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/FockRSmulLeft.lean#L37-L42

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
import Theorems.hex_5e.hex_f7.Thm_Formalism_L2_G_Model_TS_fockR_sum_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G

theorem Formalism.L2.PairingIndexBounds.Ent.fockR_sum_left {σ R ι : Type} [CommRing R] (s : Finset ι) (f : ι → MvPolynomial σ R) (g : MvPolynomial σ R) :
    fockR (∑ i ∈ s, f i) g = ∑ i ∈ s, fockR (f i) g := by sorry
