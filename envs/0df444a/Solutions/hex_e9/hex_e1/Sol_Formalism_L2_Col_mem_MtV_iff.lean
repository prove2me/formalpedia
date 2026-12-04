-- Prove2me | solution 1 for Formalism.L2.Col.mem_MtV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:32:43.610585+00:00
-- url     : https://prove2.me/submissions/a2184293-e13e-4f41-b339-c69fb92ac53f

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_29.hex_12.Thm_Formalism_L2_Col_mem_EqFun_split
import Theorems.hex_a4.hex_ef.Thm_Formalism_L2_Col_mtTy_split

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
namespace Formalism.L2.Col
theorem _root_.solution (j : ℕ) (φ : DecoSet X.E R.nV ∅ (rowSG Pr sel mu) → VV X.K (W.lamV j)) :
    φ ∈ (mtGSD W Ch sel mu P j).EqFun ↔ ∃ hφ : φ ∈ (mtKGSD W Ch sel mu j).EqFun,
      ∀ a : ↥P.grp, unipotentRightActionFormsV W Ch sel mu j a.1 ⟨φ, hφ⟩ =
        (((P.chr a)⁻¹ : X.Kˣ) : X.K) • (⟨φ, hφ⟩ : (mtKGSD W Ch sel mu j).EqFun) := by
  refine (mem_EqFun_split (mtVal W j (rowSG Pr sel mu)) (mtTy_split Ch sel mu P j).inv φ).trans ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a => Subtype.ext ?_⟩
    have := h2 ⟨a.1, a.2⟩
    rw [P.inv.inv_chr ⟨a.1, a.2⟩, P.inv_chr a, inv_inv] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a => ?_⟩
    have := congrArg Subtype.val (h2 ⟨a.1, a.2⟩)
    rw [P.inv.inv_chr ⟨a.1, a.2⟩, P.inv_chr ⟨a.1, a.2⟩, inv_inv]
    exact this
end Formalism.L2.Col
