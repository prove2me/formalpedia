-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.tensor_weyl_basis_lin_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:48:33.267123+00:00
-- url     : https://prove2.me/submissions/2b3f1505-8e07-4514-92fb-cc3ffcfc2e85

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
import Theorems.hex_58.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_dominant_natWeight_antitone
import Theorems.hex_80.hex_75.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_linearIndependent_prod_rename_of_forall
import Theorems.hex_1b.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_basis_lin_indep_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (lam : ι → DomWeight N) (κ : ι → Type)
    (b : ∀ τ, Module.Basis (κ τ) ℤ (delSq ℤ N (lam τ))) :
    LinearIndependent ℂ (fun g : (∀ τ, κ τ) => Formalism.L2.Forms.ten (fun τ => MvPolynomial.map (Int.castRingHom ℂ)
      ((b τ (g τ) : delSq ℤ N (lam τ)) : MvPolynomial (Fin N × Fin N) ℤ))) := by
  have hb : ∀ τ, LinearIndependent ℂ (fun i : κ τ => MvPolynomial.map (Int.castRingHom ℂ)
      ((b τ i : delSq ℤ N (lam τ)) : MvPolynomial (Fin N × Fin N) ℤ)) := fun τ =>
    weyl_basis_lin_indep_field le_rfl (lam τ).natW (dominant_natWeight_antitone (lam τ)) ℂ (b τ)
  exact linearIndependent_prod_rename_of_forall κ (fun τ (i : κ τ) => MvPolynomial.map (Int.castRingHom ℂ)
      ((b τ i : delSq ℤ N (lam τ)) : MvPolynomial (Fin N × Fin N) ℤ)) hb
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
