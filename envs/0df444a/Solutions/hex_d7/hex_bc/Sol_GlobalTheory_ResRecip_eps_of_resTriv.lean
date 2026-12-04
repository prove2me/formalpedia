-- Prove2me | solution 1 for GlobalTheory.ResRecip.eps_of_resTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:23:45.33386+00:00
-- url     : https://prove2.me/submissions/88d47f14-14fb-4c87-ae41-16c7675971e8

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_16.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TamePairingStatement
import Definitions.hex_84.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvCupPairingOfInvCupCharactersStatement
import Definitions.hex_f1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumInvEqZeroOfUnramifiedCocycleStatement
import Definitions.hex_94.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleUnramifiedOutsideVanishOnKernelStatement
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActsTriviallyResidualOfComplexConjugateStatement
import Definitions.hex_da.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCupPairingReducedCocyclesStatement
import Definitions.hex_11.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityAuxiliaryPlacesSecondHalf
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.Published.PoitouTate GlobalTheory.ResSel GlobalTheory.PrimeToInertia GlobalTheory.TwistDet GlobalTheory.AntiRamConj
open GlobalTheory GlobalTheory.ResRecip
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {i : X.Tw} {s : X.Sig i}
  {K : Type} [Field K] [Algebra (X.O0 i) K] [TopologicalSpace K] [DiscreteTopology K]
  {ρ : GE N →* GL (Fin D.R.r) (X.O0 i)}
omit [TopologicalSpace K] [DiscreteTopology K]
namespace GlobalTheory.ResRecip
theorem _root_.solution (hK : IsRes i K) {g : GE N} (hg : ResTriv i s g) :
    algebraMap (X.O0 i) K ((eps0 X i g : (X.O0 i)ˣ) : X.O0 i) = 1 := by
  have h := hK (((eps0 X i g : (X.O0 i)ˣ) : X.O0 i) - 1) (by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hg.2, map_one, sub_self])
  rwa [map_sub, map_one, sub_eq_zero] at h
end GlobalTheory.ResRecip
