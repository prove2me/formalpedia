-- Prove2me | solution 1 for GlobalTheory.Schubert.degFl_flagMap_rename_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:17:38.729521+00:00
-- url     : https://prove2.me/submissions/32169104-eaf0-4c71-becf-2fec53545c22

import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_bc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegFlFlagMapRenamePerm
import Theorems.hex_be.hex_75.Thm_GlobalTheory_Schubert_degFl_rename_perm
import Theorems.hex_9f.hex_1c.Thm_GlobalTheory_Schubert_flagMap_rename
import Theorems.hex_05.hex_18.Thm_GlobalTheory_Schubert_prod_sign_eq
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Schubert
namespace GlobalTheory.Schubert
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (w : ∀ τ, Equiv.Perm (Fin (Dw.mult τ))) (Q : MvPolynomial (GlobalTheory.GoodMetric.Root Dw.mult) ℝ) :
    Formalism.DegreeFormula.degFl (GlobalTheory.AllWt.Psi H) (Dw.p + Dw.q) (GlobalTheory.Schubert.flagMap Dw (MvPolynomial.rename
              (fun x : GlobalTheory.GoodMetric.Root Dw.mult => (⟨x.1, w x.1 x.2⟩ : GlobalTheory.GoodMetric.Root Dw.mult)) Q)) =
      (((∏ τ, Equiv.Perm.sign (w τ) : ℤˣ) : ℤ) : ℝ) *
        Formalism.DegreeFormula.degFl (GlobalTheory.AllWt.Psi H) (Dw.p + Dw.q) (GlobalTheory.Schubert.flagMap Dw Q) := by
  rw [flagMap_rename, degFl_rename_perm, prod_sign_eq]
  push_cast
  rfl
end GlobalTheory.Schubert
