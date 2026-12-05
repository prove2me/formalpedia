-- Prove2me | solution 1 for GlobalTheory.SectionProduct.exists_forall_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:44.848112+00:00
-- url     : https://prove2.me/submissions/2b38bfd3-6ae5-40d7-a603-af7997e0d4e9

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BirationalOfFormRatiosFullTrdegStatement
import Definitions.hex_dc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitRecord
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CuspEqZeroOfGenericValues
import Definitions.hex_69.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveLocOfCountQAt
import Definitions.hex_a6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimesStatement
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPointsStatement
import Definitions.hex_10.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FractionToIntegralSectionSmulEq
import Theorems.hex_25.hex_16.Thm_GlobalTheory_SectionProduct_exists_sub_mem
import Theorems.hex_1b.hex_c9.Thm_GlobalTheory_SectionProduct_map_mem_of_mem_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
open GlobalTheory GlobalTheory.SectionProduct
variable {K Fr : Type} [Field K] [CommRing Fr] [Algebra K Fr] (J : Ideal Fr)
  {ι : Type} {R : ι → Type} [∀ c, CommRing (R c)] [∀ c, Algebra K (R c)] (φ : ∀ c, Fr →ₐ[K] R c)
theorem solution [Finite ι]
    (hone : ∀ Q : Ideal Fr, Q.IsPrime → J ≤ Q → ∀ c c', RingHom.ker (φ c) ≤ Q → RingHom.ker (φ c') ≤ Q → c = c')
    (hloc : ∀ c (r : R c), ∃ a p : Fr,
      (∀ Q : Ideal Fr, Q.IsPrime → J ≤ Q → RingHom.ker (φ c) ≤ Q → p ∉ Q) ∧ φ c p * r = φ c a)
    (r : ∀ c, R c) : ∃ b : Fr, ∀ c, φ c b - r c ∈ Ideal.map (φ c) J := by
  choose b hb using fun c => exists_sub_mem J φ (hloc c) (r c)
  have hcop : Pairwise (Function.onFun IsCoprime fun c => J ⊔ RingHom.ker (φ c)) := by
    intro c c' hcc'
    show IsCoprime (J ⊔ RingHom.ker (φ c)) (J ⊔ RingHom.ker (φ c'))
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hcc' (hone M hM.isPrime ((le_sup_left.trans le_sup_left).trans hle) c c'
      ((le_sup_right.trans le_sup_left).trans hle) ((le_sup_right.trans le_sup_right).trans hle))
  obtain ⟨f, hf⟩ := Ideal.exists_forall_sub_mem_ideal hcop b
  refine ⟨f, fun c => ?_⟩
  have h1 := map_mem_of_mem_sup J φ (hf c)
  have h2 := Ideal.add_mem _ h1 (hb c)
  rwa [map_sub, sub_add_sub_cancel] at h2
