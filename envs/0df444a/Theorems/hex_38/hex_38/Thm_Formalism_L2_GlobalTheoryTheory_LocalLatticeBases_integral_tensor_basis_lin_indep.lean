-- Prove2me | Theorems.hex_38.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_integral_tensor_basis_lin_indep
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.integral_tensor_basis_lin_indep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:33.939716+00:00
-- url     : https://prove2.me/theorems/383882f6-d841-5cfd-9c72-842d7f5db7a0
-- title:
--   Local Lattice Bases: integral tensor basis lin indep
-- statement:
--   The Local Lattice Bases construction uses the integral tensor basis lin indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/IntegralTensorBasisLinIndep.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/IntegralTensorBasisLinIndep.lean#L72-L79

import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_c3.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_IntegralTensorBasisLinIndep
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.integral_tensor_basis_lin_indep (w : D.what₂.places.Pl) {N : ℕ} (lam : D.what₂.Tau → DomWeight N) (κ : D.what₂.Tau → Type)
    (b : ∀ τ, Module.Basis (κ τ) ℤ (delSq ℤ N (lam τ))) :
    LinearIndependent (bwA_Ow D w) (fun g : (∀ τ, κ τ) => Formalism.L2.Forms.ten (fun τ =>
      MvPolynomial.map (Int.castRingHom ℂ) ((b τ (g τ) : delSq ℤ N (lam τ)) : MvPolynomial (Fin N × Fin N) ℤ))) := by sorry
