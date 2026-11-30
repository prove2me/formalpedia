-- Prove2me | Theorems.hex_2e.hex_54.Thm_GlobalTheory_TateFin_actQ_locallyConstant
-- name    : GlobalTheory.TateFin.actQ_locallyConstant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:29:50.628374+00:00
-- url     : https://prove2.me/theorems/2e5404a1-e9c2-5503-b11b-dd7bf1e74a2d
-- title:
--   Tate Fin: act Q locally Constant
-- statement:
--   The Tate Fin construction uses the act Q locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TatePairingLatticeQuotientsNondegenerate.lean#L329-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TatePairingLatticeQuotientsNondegenerate.lean#L329-L343

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_03.hex_42.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_Transport
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateFin
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
variable {LL : Type} [Field LL] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra O LL] [IsFractionRing O LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  {V' : Type} [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']

theorem GlobalTheory.TateFin.actQ_locallyConstant {G Qp : Type} [Group G] [TopologicalSpace G] [Field Qp] [Algebra Qp LL]
    [TopologicalSpace LL] [IsTopologicalRing LL] (hopen : IsOpen (Set.range (algebraMap O LL)))
    (A : GRep G Qp LL O) (L : Lattice (O := O) A.ρ) {ϖ : O} (hϖ : ϖ ≠ 0) (r : ℕ)
    (hI : StableSub L (Ideal.span {ϖ ^ r} • ⊤ : Submodule O L.T))
    (y : L.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O L.T)) :
    IsLocallyConstant fun g => actQ L _ hI g y := by sorry
