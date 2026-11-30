-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.restLowTan_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:27:50.589578+00:00
-- url     : https://prove2.me/submissions/34609eaa-7669-46f8-9bc5-0b7b0db9ff00

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
import Theorems.hex_a1.hex_29.Thm_Formalism_MainNotions_G_ColumnFamilies_linearIndependent_standardWords_by_weight
import Theorems.hex_2a.hex_de.Thm_Formalism_MainNotions_G_ColumnFamilies_evalSpec_rename_embedding_eq_self
import Theorems.hex_33.hex_a7.Thm_Formalism_MainNotions_G_ColumnFamilies_evalSpec_rename_complement_eq_const
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_G_ColumnFamilies_tangentDecode_castAdd_eq_none
import Theorems.hex_c1.hex_65.Thm_Formalism_MainNotions_LemmaBAlt_dcdTan_1
import Theorems.hex_4d.hex_4a.Thm_Formalism_MainNotions_LemmaBAlt_dcdTan_2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hE4 : TypeSumsByEvaluation) (hP : ExternalProductBasis) : RestLowTan := by
  intro F _ _ N r K LL B i pi hpi
  rw [← (hP F N r K LL B).2]
  refine linearIndependent_standardWords_by_weight D F LL i pi hE4 (Fin.natAdd r) (dcdTan r K) (dcdTan_1 r K) (dcdTan_2 r K) hpi (pvec F r K LL B)
    (fun x => x.1.2.1) (fun x => x.1.2.2) (fun x => ?_) (fun x => x.2.2.2) (fun x y => ?_)
  · obtain ⟨_, b'', _, _, h2⟩ := x.2.1
    exact ⟨b'', h2⟩
  · refine ⟨eval (fun v : Fin N × Fin r => y (v.1, Fin.castAdd K v.2)) (Psi F x.1.1.1 x.1.1.2), ?_⟩
    show Tev (dcdTan r K) y (rename (fun v : Fin N × Fin r => (v.1, Fin.castAdd K v.2)) (Psi F x.1.1.1 x.1.1.2) *
      rename (fun v : Fin N × Fin K => (v.1, Fin.natAdd r v.2)) (Psi F x.1.2.1 x.1.2.2)) = _
    rw [map_mul, evalSpec_rename_embedding_eq_self _ _ (dcdTan_1 r K), evalSpec_rename_complement_eq_const _ _ (tangentDecode_castAdd_eq_none r K),
      ← MvPolynomial.smul_eq_C_mul]
end Formalism.MainNotions.G.ColumnFamilies
