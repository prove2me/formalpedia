-- Prove2me | Theorems.hex_09.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_integral_span_eq_tensor_span
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.integral_span_eq_tensor_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:47.760593+00:00
-- url     : https://prove2.me/theorems/0968b280-0ee8-5f18-bffd-5e3af1b203b3
-- title:
--   Local Lattice Bases: integral span eq tensor span
-- statement:
--   The Local Lattice Bases construction uses the integral span eq tensor span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/IntegralTensorBasisLinIndep.lean#L20-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/IntegralTensorBasisLinIndep.lean#L20-L70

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.integral_span_eq_tensor_span (w : D.what₂.places.Pl) {N : ℕ} (lam : D.what₂.Tau → DomWeight N) (κ : D.what₂.Tau → Type)
    [∀ τ, Fintype (κ τ)] (b : ∀ τ, Module.Basis (κ τ) ℤ (delSq ℤ N (lam τ))) :
    ((Formalism.L2.Forms.IntSpan D w lam : AddSubgroup _) : Set (MvPolynomial (D.what₂.Tau × Fin N × Fin N) ℂ)) =
      (Submodule.span (bwA_Ow D w) (Set.range fun g : (∀ τ, κ τ) => Formalism.L2.Forms.ten (fun τ =>
        MvPolynomial.map (Int.castRingHom ℂ) ((b τ (g τ) : delSq ℤ N (lam τ)) : MvPolynomial (Fin N × Fin N) ℤ))) : Set _) := by sorry
