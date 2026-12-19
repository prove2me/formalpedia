-- Prove2me | Theorems.hex_37.hex_1d.Thm_UpperTheory_V_Th_ncard_traceZero_twisted_cocycles_le_coboundaries_mul
-- name    : UpperTheory.V.Th.ncard_traceZero_twisted_cocycles_le_coboundaries_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:37:09.275253+00:00
-- url     : https://prove2.me/theorems/371db750-bf4e-5e6c-a978-f5d9a4a7b4a1
-- title:
--   Th: ncard trace Zero twisted cocycles le coboundaries mul
-- statement:
--   The Th construction uses the ncard trace Zero twisted cocycles le coboundaries mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CyclicReductionCohomology/NcardTraceZeroTwistedCocyclesLeCoboundariesMul.lean#L217-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CyclicReductionCohomology/NcardTraceZeroTwistedCocyclesLeCoboundariesMul.lean#L217-L279

import Definitions.hex_6c.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_DualPair
import Definitions.hex_1b.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_FinTwO
import Definitions.hex_0d.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_OmFacts
import Definitions.hex_1d.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_SolCnt
import Definitions.hex_21.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CyclicReductionCohomology_NcardTraceZeroTwistedCocyclesLeCoboundariesMul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.HV UpperTheory.V.Th GlobalTheory.GalOfCusp

theorem UpperTheory.V.Th.ncard_traceZero_twisted_cocycles_le_coboundaries_mul :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (n : ℕ) (y : Pt G0.frame O n) (q : ℕ) (sg : Fin q → G0.G₀), PhiCond G0.Γ l → DetO y (Set.range sg) → ∃ C : ℕ, ∀ m, {z | z ∈ Tw y m ∧ ∀ j (k : ℕ), (z (sg j) * y.ρ0 m (sg j) ^ k).trace = 0}.ncard ≤ (TwB y m).ncard * Nat.card (ResidueField O) ^ C := by sorry
