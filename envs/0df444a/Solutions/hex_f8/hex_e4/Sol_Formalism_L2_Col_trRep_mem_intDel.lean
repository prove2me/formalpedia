-- Prove2me | solution 1 for Formalism.L2.Col.trRep_mem_intDel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:18:48.641043+00:00
-- url     : https://prove2.me/submissions/29425ba2-c18a-4b14-862d-de66aad6d65a

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_d0.hex_2b.Thm_Formalism_L2_Col_trRep_eq_onForms
import Theorems.hex_ad.hex_97.Thm_Formalism_L2_Col_GFam_mem_intDel
import Theorems.hex_d7.hex_a0.Thm_Formalism_L2_Col_GSD_Iso_mem_intDel
import Theorems.hex_ca.hex_c3.Thm_Formalism_L2_Col_GSD_mem_intDel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
variable {A : Type} [Group A] (ι : A →* GLG X.E n SG) (hι : ∀ a w, (Λ w).NormBy (ι a w))
namespace Formalism.L2.Col
theorem _root_.solution (hC : C.Eqv) (a : A) (φ : (formGSD C Λ).EqFun) :
    trRep C Λ ι hι a φ ∈ (formGSD C Λ).intDel ↔ φ ∈ (formGSD C Λ).intDel := by
  rw [trRep_eq_onForms C Λ ι hι hC]
  exact GSD.Iso.mem_intDel _ φ
end Formalism.L2.Col
