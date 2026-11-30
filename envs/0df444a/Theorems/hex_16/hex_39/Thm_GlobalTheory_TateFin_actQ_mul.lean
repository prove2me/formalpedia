-- Prove2me | Theorems.hex_16.hex_39.Thm_GlobalTheory_TateFin_actQ_mul
-- name    : GlobalTheory.TateFin.actQ_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:14:21.29204+00:00
-- url     : https://prove2.me/theorems/1639ba04-ad6f-5890-91ac-665881d99a59
-- title:
--   Tate Fin: act Q mul
-- statement:
--   The Tate Fin construction uses the act Q mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TatePairingLatticeQuotientsNondegenerate.lean#L321-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TatePairingLatticeQuotientsNondegenerate.lean#L321-L327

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
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]

theorem GlobalTheory.TateFin.actQ_mul {G : Type} [Group G] {ρ : Representation LL G V} (L : Lattice (O := O) ρ)
    (I : Submodule O L.T) (hI : StableSub L I) (g h : G) (y : L.T ⧸ I) :
    actQ L I hI (g * h) y = actQ L I hI g (actQ L I hI h y) := by sorry
