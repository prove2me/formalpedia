-- Prove2me | solution 1 for Formalism.L2.Col.GSD.iSup_extL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:24:41.914182+00:00
-- url     : https://prove2.me/submissions/8a07f8a4-f00e-4525-aa3c-2e006dc90cf8

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Theorems.hex_bc.hex_f6.Thm_Formalism_L2_Col_GSD_map_intDel_free
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok) (hf : S.Free)
namespace Formalism.L2.Col
namespace GSD
theorem _root_.solution : (⨆ c, S.extL h hf c) = S.intDel := by
  classical
  have : Finite S.Cl := h.fin_orb
  have e1 : S.intDel = (Submodule.pi Set.univ fun c => S.Del (S.outSec.rep c)).map
      (((S.resFree h S.outSec hf).symm : (S.Cl → S.V) →ₗ[K] S.EqFun).restrictScalars (𝓞 K)) := by
    rw [← S.map_intDel_free h S.outSec hf, ← Submodule.map_comp]
    have : (((S.resFree h S.outSec hf).symm : (S.Cl → S.V) →ₗ[K] S.EqFun).restrictScalars (𝓞 K)) ∘ₗ
        ((S.resFree h S.outSec hf : S.EqFun →ₗ[K] (S.Cl → S.V)).restrictScalars (𝓞 K)) = LinearMap.id := by
      ext1 φ
      exact (S.resFree h S.outSec hf).symm_apply_apply φ
    rw [this, Submodule.map_id]
  rw [e1, ← Submodule.iSup_map_single, Submodule.map_iSup]
  refine iSup_congr fun c => ?_
  rw [← Submodule.map_comp]
  rfl
end GSD
end Formalism.L2.Col
