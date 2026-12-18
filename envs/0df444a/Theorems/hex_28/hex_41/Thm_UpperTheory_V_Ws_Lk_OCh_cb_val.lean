-- Prove2me | Theorems.hex_28.hex_41.Thm_UpperTheory_V_Ws_Lk_OCh_cb_val
-- name    : UpperTheory.V.Ws.Lk.OCh.cb_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:36:12.951092+00:00
-- url     : https://prove2.me/theorems/284172e2-c3ad-5633-9009-867dedb72e7a
-- title:
--   OCh: cb val
-- statement:
--   The OCh construction uses the cb val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/UnipotentIdempotents/TCont.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/UnipotentIdempotents/TCont.lean#L94-L95

import Definitions.hex_1a.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_IsAlgClosureField
import Definitions.hex_a4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_UnipotentIdempotents_TCont
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2f.hex_47.Thm_Formalism_BehrendSets_E4_residue
import Theorems.hex_d4.hex_bd.Thm_Formalism_HermitianLatticeCounting_Final_S8_residue
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.GalOfCusp
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Lk
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c}

theorem UpperTheory.V.Ws.Lk.OCh.cb_val {T : Tower D} {c' : Coef l} {h : c.O ≤ c'.O} (X : OCh T c' h) (i : Fin 4) (g : G T.L Ω) :
    (X.cb i g : ResidueField c'.O) = residue c'.O (X.κ g * inc h (chi D T.pr i (resQ T.L g))) := by sorry
