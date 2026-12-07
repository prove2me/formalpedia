-- Prove2me | Theorems.hex_44.hex_34.Thm_GlobalTheory_T_cocycleExtension_conductorTwistedCharacter_admissible
-- name    : GlobalTheory.T.cocycleExtension_conductorTwistedCharacter_admissible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:58:00.224486+00:00
-- url     : https://prove2.me/theorems/4434b47f-ab15-5e88-b686-044c6adf05bf
-- title:
--   T: cocycle Extension conductor Twisted Character admissible
-- statement:
--   The T construction uses the cocycle Extension conductor Twisted Character admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleExtensionConductorTwistedCharacterAdmissi.lean#L53-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleExtensionConductorTwistedCharacterAdmissi.lean#L53-L86

import Mathlib
import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_1a.hex_6b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPresCutCocycleLocalCoefficient
import Definitions.hex_10.hex_b4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsAdmissibleExtensionLatticeTensor
import Definitions.hex_1b.hex_3b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPresOfInjectiveEquivariant
import Definitions.hex_a8.hex_4a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsCyclicGeneratorLamPowerQuotient
import Definitions.hex_71.hex_06.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsEmbeddingAndEigenvectorsOfAdmissibleDecomp
import Definitions.hex_d8.hex_ed.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_IotaCInjectiveAndEquivariant
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodORingOfIntegers
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistedCharacterCocycleOfTorsionLocalCocyc
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleExtensionConductorTwistedCharacterAdmissi
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases

theorem GlobalTheory.T.cocycleExtension_conductorTwistedCharacter_admissible : ∀ (D : D7) (HW : HWOf D.loc) (i : D.nd.Loc)
    (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))
    (π : D.nd.X i) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (hA : CaseA (D.nbr i w hw).Kw C.LL) (lam : ↥(OL C.LL)), Irreducible lam →
    ∀ (θ : Br.G D.nbr i w hw →* (↥(OL C.LL))ˣ)
      (h w' η : ZMod (finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) → ℕ)
      (typ : ZMod (finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) → Bool)
      (U : ZMod (finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) → Multiset ℤ),
    SetC HW r ρ π C hA lam θ h w' η typ U → GoodR D.nd i r → π ∈ D.nd.Z i → TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π →
    TruncatedSeriesCountingIdentities.FamilyContinuous i r →
    ∀ c ∈ Finset.Icc 1 D.R.t, ∀ z ∈ cutCoc i w hw r Set.univ (chiRatO D.nd i c), ∀ (a : ℕ)
      (z' : Br.G D.nbr i w hw → ↥(latOne (LL := ↥C.LL.1) Subtype.val_injective (chiT C θ c)).T ⊗[↥(OL C.LL)] ↥(Xq ↥C.LL.1 lam a)),
    tableLineDegreeTwo.IsCoc (latOne (LL := ↥C.LL.1) Subtype.val_injective (chiT C θ c)) ↥(Xq ↥C.LL.1 lam a) (chiT C θ 1) z' →
    (∀ g, iotaC ↥C.LL.1 lam a (z' g) = liftQ C.le 1 (z g)) →
    tableLineDegreeTwo.IsAdmCoc (Br.PD D.loc D.nbr i w hw) (embC HW C hA) lam (tableLineDegreeTwo.jTil U w' D.R.t)
      (tableLineDegreeTwo.resPoly (repV C (twistM (locOC C (WpO D.nd i ρ π)) θ)) (chiT C θ) D.R.t) (latOne (LL := ↥C.LL.1) Subtype.val_injective (chiT C θ c))
      ↥(Xq ↥C.LL.1 lam a) (chiT C θ 1) z' := by sorry
