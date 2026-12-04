-- Prove2me | solution 1 for GlobalTheory.HL.AbsGenMass.sum_eq_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:49.689308+00:00
-- url     : https://prove2.me/submissions/01ad8e5c-116d-40f0-b2c8-92546103b111

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_9c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnesses
import Definitions.hex_97.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetFrameClassProperties
import Definitions.hex_71.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerStabilizersCommensurableVolume
import Definitions.hex_f3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTerms
import Definitions.hex_b2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesComplementUnitaryActsOnTerms
import Definitions.hex_51.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Equality
import Definitions.hex_cb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalLeGeneric
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumTransversalEqTsumOrbitQuotientGeneral
import Definitions.hex_f8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfStabilizerSmulEqConj
import Definitions.hex_a8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TsumOrbitNormaliser
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassOrbitClass
import Definitions.hex_da.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportUnitaryMassStatement
import Definitions.hex_cc.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairCoordinatesTransportInnerDataStatement
import Definitions.hex_f3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinatesStatement
import Definitions.hex_ca.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsCorrespondStatement
import Definitions.hex_0d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairAmplitudeMassRepsEqOrbitsStatement
import Definitions.hex_a6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsWtEqMulNuStatement
import Definitions.hex_a1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairTsumRepsEqConstMulOrbitsStatement
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesLocalHeightEqResidueCardStatement
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTotalMassLeGenericMass
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_40.Thm_GlobalTheory_FrameAct_stabiliser_acts_on_terms
import Theorems.hex_82.hex_30.Thm_GlobalTheory_HL_CoordDatum_transport
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_9a.hex_ba.Thm_GlobalTheory_HL_CoordMass_transport
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_75.hex_76.Thm_GlobalTheory_HL_TermBasic_term_basic
import Theorems.hex_9f.hex_bc.Thm_GlobalTheory_HL_volSt
import Theorems.hex_fd.hex_5e.Thm_GlobalTheory_T_framePairCoordinates_transport_unitary_mass
import Theorems.hex_ea.hex_55.Thm_GlobalTheory_T_isTerm_and_om_eq_of_coord_isTermOver
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_tsum_transversal_eq_tsum_orbitQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.AbsGenMass
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable {P : LocNG.FPair H r} {S : Frames M.L r k}
namespace GlobalTheory.HL.AbsGenMass
theorem _root_.solution (hM : M.OK) (c : Coord P S) (R : LocNG.Reps P) (d : LocNG.Datum P)
    (C : Term V M r → Prop) (Q : Submodule M.L.O S.V → Prop)
    (hQ : ∀ s ∈ S.St, ∀ Λ, S.IsTerm (c.dat d) Λ → Q Λ → Q (s • Λ))
    (hC : ∀ t, LocNG.IsTermOver P d t → (C t ↔ Q (c.lat t.abelian₂))) :
    ∑' t : {t // t ∈ R.RT d ∧ C t}, ENNReal.ofReal (LocNG.mu P t.1) = S.mass (c.dat d) Q := by
  have := hM.loc
  have := hM.char0
  have T17 := GlobalTheory.T.framePairCoordinates_transport_unitary_mass M hM H r k P S c
  have T22 := GlobalTheory.T.isTerm_and_om_eq_of_coord_isTermOver M hM H r k P S c
  have TR := GlobalTheory.HL.CoordUnip.transport M hM H r k P S c
  have hSt : ∀ g, g ∈ P.St ↔ c.grp g ∈ S.St := TR.2.2.2.1
  have hlat : ∀ g Λ, c.lat (LocNG.img g Λ) = c.grp g • c.lat Λ := T17.2.2.2.1
  have hinjlat : Function.Injective c.lat := T17.2.2.1.injective
  have hmu : ∀ t : Term V M r, LocNG.mu P t = S.mu (c.lat t.abelian₂) := T17.2.2.2.2.2
  have hT : ∀ g : S.St, ∀ Λ, (S.IsTerm (c.dat d) Λ ∧ Q Λ) → (S.IsTerm (c.dat d) (g • Λ) ∧ Q (g • Λ)) := by
    rintro ⟨g, hg⟩ Λ ⟨h1, h2⟩
    exact ⟨(GlobalTheory.FrameAct.stabiliser_acts_on_terms M.L r k S _ _ h1 g hg).1, hQ g hg Λ h1 h2⟩
  have hι : ∀ a : {t // t ∈ R.RT d ∧ C t}, S.IsTerm (c.dat d) (c.lat a.1.abelian₂) ∧ Q (c.lat a.1.abelian₂) := by
    rintro ⟨t, htR, hCt⟩
    have hto : LocNG.IsTermOver P d t := (R.hRT d).1 htR
    exact ⟨(T22.1 d t hto).1, (hC t hto).1 hCt⟩
  have hsurj : ∀ Λ, (S.IsTerm (c.dat d) Λ ∧ Q Λ) →
      ∃ a : {t // t ∈ R.RT d ∧ C t}, ∃ g : S.St, g • c.lat a.1.abelian₂ = Λ := by
    rintro Λ ⟨hΛ, hQΛ⟩
    obtain ⟨t, hto, rfl⟩ := T22.2.1 d Λ hΛ
    obtain ⟨y, hyR, s, hs, hts⟩ := (R.hRT d).2.1 t hto
    have hyo : LocNG.IsTermOver P d y := (R.hRT d).1 hyR
    have hsS : c.grp s ∈ S.St := (hSt s).mp hs
    have hΛeq : c.lat t.abelian₂ = c.grp s • c.lat y.abelian₂ := by rw [hts, hlat]
    have hQy : Q (c.lat y.abelian₂) := by
      have := hQ (c.grp s)⁻¹ (inv_mem hsS) _ hΛ hQΛ
      rwa [hΛeq, inv_smul_smul] at this
    exact ⟨⟨y, hyR, (hC y hyo).2 hQy⟩, ⟨c.grp s, hsS⟩, hΛeq.symm⟩
  have hinj : ∀ a b : {t // t ∈ R.RT d ∧ C t},
      (∃ g : S.St, g • c.lat a.1.abelian₂ = c.lat b.1.abelian₂) → a = b := by
    intro a b hex
    obtain ⟨g, hab⟩ := hex
    have hs : c.grp.symm g ∈ P.St := (hSt _).mpr (by simp only [MulEquiv.apply_symm_apply]; exact g.2)
    have hba : b.1.abelian₂ = LocNG.img (c.grp.symm g) a.1.abelian₂ := by
      apply hinjlat
      rw [hlat, MulEquiv.apply_symm_apply]
      exact Eq.symm hab
    exact Subtype.ext ((R.hRT d).2.2 a.1 a.2.1 b.1 b.2.1 ⟨_, hs, hba⟩)
  have hφ : ∀ g : S.St, ∀ Λ, (S.IsTerm (c.dat d) Λ ∧ Q Λ) →
      ENNReal.ofReal (S.mu (g • Λ)) = ENNReal.ofReal (S.mu Λ) := by
    rintro ⟨g, hg⟩ Λ ⟨hΛ, -⟩
    have hlatΛ : IsLat M.L Λ := (GlobalTheory.HL.TermBasic.term_basic M.L r k S _ _ hΛ).1.1
    exact congrArg ENNReal.ofReal (((GlobalTheory.HL.volSt M.L r k S).1 Λ hlatΛ).2.2 g hg)
  have key := (GlobalTheory.tsum_transversal_eq_tsum_orbitQuotient (G := S.St)
    (fun a : {t // t ∈ R.RT d ∧ C t} => c.lat a.1.abelian₂)
    (fun Λ => S.IsTerm (c.dat d) Λ ∧ Q Λ) hT hι hsurj hinj).2 (fun Λ => ENNReal.ofReal (S.mu Λ)) hφ
  simp only [hmu]
  unfold GlobalTheory.HL.Frames.mass
  convert key
end GlobalTheory.HL.AbsGenMass
