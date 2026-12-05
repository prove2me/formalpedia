-- Prove2me | solution 1 for GlobalTheory.ConjAvg.isHecke_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:44.837747+00:00
-- url     : https://prove2.me/submissions/2db89158-8517-4a82-849e-dd4889f76d34

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfNotFinite
import Theorems.hex_cd.hex_74.Thm_P2M_GlobalTheory_ConjAvg_conj_mem__9301724a07c9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ConjAvg
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem solution {K K' : Subgroup G} (hle : K' ≤ K) (hn : (K'.subgroupOf K).Normal) {j : G} (hj : j ∈ K)
    {f : G → ℂ} (hf : IsHecke K' f) : IsHecke K' (fun g => f (j⁻¹ * g * j)) := by
  refine ⟨?_, fun k hk x => ⟨?_, ?_⟩⟩
  · exact hf.1.comp_homeomorph ((Homeomorph.mulLeft j⁻¹).trans (Homeomorph.mulRight j))
  · have e : j⁻¹ * (k * x) * j = (j⁻¹ * k * j) * (j⁻¹ * x * j) := by group
    simp only [e, (hf.2 _ (conj_mem' hle hn hj hk) _).1]
  · have e : j⁻¹ * (x * k) * j = (j⁻¹ * x * j) * (j⁻¹ * k * j) := by group
    simp only [e, (hf.2 _ (conj_mem' hle hn hj hk) _).2]
