-- Prove2me | solution 1 for MassDataMassesW.massAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:00:15.77616+00:00
-- url     : https://prove2.me/submissions/aa4d898a-9448-469a-9b2c-9f222b3ed535

import Definitions.hex_26.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StabFiniteOf
import Definitions.hex_20.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassUnfoldHolds
import Definitions.hex_68.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousSplitA
import Definitions.hex_56.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_CountableRatOf
import Definitions.hex_1b.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassHNonneg
import Theorems.hex_de.hex_f2.Thm_MassDataMassesW_massH_nonneg
import Theorems.hex_76.hex_9e.Thm_MassDataMassesW_covol_eq_of_fd
import Theorems.hex_d2.hex_4b.Thm_MassDataMassesW_fdExistsH_holds
import Theorems.hex_f9.hex_7d.Thm_MassDataMassesW_massUnfold_holds
import Theorems.hex_00.hex_bb.Thm_MassDataMassesW_stabFinite_of
import Theorems.hex_79.hex_03.Thm_MassDataMassesW_volHTie_holds
import Theorems.hex_64.hex_3e.Thm_P2M_MassDataMassesW_isClosed_stabT__c65bdd25113f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
open MassDataMassesW
namespace MassDataMassesW
theorem _root_.solution (hH : HinfCompact) (hK : KCompactOpen) (hC : ClassFinite) : MassAll := by
  intro D X hb u hT
  have : FiniteDimensional X.B.I.F X.B.I.E :=
    Module.finite_of_finrank_pos (by rw [X.B.I.cm.deg2]; norm_num)
  have hN := X.measW_norm u
  have hcs := hH X u
  have hfin : MassFinite (G := ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) (GamH X u) (KH X u) :=
    ⟨hC X u, stabFinite_of hH hK X u⟩
  obtain ⟨𝓕, h𝓕⟩ := fdExistsH_holds X u
  have hU := massUnfold_holds X u hN hcs (hK X).1 (hK X).2 hfin 𝓕 h𝓕
  have hcov : covol (X.measW u).μH = ((X.measW u).μH 𝓕).toReal :=
    covol_eq_of_fd X.B.I.cm.sig X.B.I.J _ (X.measW u).μH hN.1.toIsMulLeftInvariant 𝓕 h𝓕
  have hV := volHTie_holds X hb u hT

  have h1 := hN.2.1
  have h2 := hN.2.2.1
  have ha0 : (X.measW u).μHinf Set.univ ≠ 0 :=
    (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
  have haT : (X.measW u).μHinf Set.univ ≠ ⊤ :=
    (h1.toIsFiniteMeasureOnCompacts.lt_top_of_isCompact (@isCompact_univ _ _ (hH X u))).ne
  have hKo : IsOpen (Subtype.val ⁻¹' (KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) :
      Set ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) :=
    (hK X).2.preimage continuous_subtype_val
  have hb0 : (X.measW u).μHf (Subtype.val ⁻¹' (KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J))) ≠ 0 :=
    h2.toIsOpenPosMeasure.open_pos _ hKo ⟨1, (KX X).one_mem⟩
  have hcl : IsClosed ((Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) :
      Subgroup (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) :=
    isClosed_stabT' X.B.I.cm.sig X.B.I.J (Af X.B.I.F) (tupH (frameOf X u))
  have hbT : (X.measW u).μHf (Subtype.val ⁻¹' (KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J))) ≠ ⊤ :=
    (h2.toIsFiniteMeasureOnCompacts.lt_top_of_isCompact
      (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (hK X).1)).ne
  have ha : 0 < ((X.measW u).μHinf Set.univ).toReal := ENNReal.toReal_pos ha0 haT
  have hb' : 0 < ((X.measW u).μHf (Subtype.val ⁻¹' (KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)))).toReal :=
    ENNReal.toReal_pos hb0 hbT
  unfold MassAt
  rw [hcov, hU, hV, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (massH_nonneg X u)]
  field_simp
end MassDataMassesW
