-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.upL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:12:44.442551+00:00
-- url     : https://prove2.me/submissions/2defbb23-730f-4a11-9b2f-4ef6bba2d340

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Theorems.hex_05.hex_b5.Thm_Formalism_L2_Col_modP_mk_rep
import Theorems.hex_2f.hex_43.Thm_Formalism_L2_Col_DecoSet_up_val
import Theorems.hex_4d.hex_7a.Thm_Formalism_L2_DIV_mk_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
open Formalism.L2.Col.DecoSet
namespace Formalism.L2.Col.DecoSet
theorem _root_.solution (d : DecoSet E n ST SG) (P : ST) (hP : MoveHyp ST SG P) {q : 𝓞 E} (hq : q ∈ P.1.asIdeal)
    (hq2 : q ∉ P.1.asIdeal ^ 2) {x : d.lv P} (hx : d.fv P x = 1) : d.upL P q x ∈ d.upSet P q := by
  have h1 : d.1.f P (modP.rep x) = 1 := by
    rw [← d.fv_mk P ⟨modP.rep x, modP.rep_mem x⟩, modP.mk_rep, hx]
  exact ⟨modP.rep x, modP.rep_mem x, h1, d.up_val P hP hq hq2 (modP.rep_mem x) h1⟩
end Formalism.L2.Col.DecoSet
