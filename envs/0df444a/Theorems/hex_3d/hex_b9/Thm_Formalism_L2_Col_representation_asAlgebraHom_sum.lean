-- Prove2me | Theorems.hex_3d.hex_b9.Thm_Formalism_L2_Col_representation_asAlgebraHom_sum
-- name    : Formalism.L2.Col.representation_asAlgebraHom_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:53:44.88347+00:00
-- url     : https://prove2.me/theorems/3db9926d-8836-57d5-b9a2-0b643aa0016f
-- title:
--   Col: representation as Algebra Hom sum
-- statement:
--   The Col construction uses the representation as Algebra Hom sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L38-L40

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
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
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG) {A : Type} [Group A] [Fintype A]
  (ι : A →* GLG X.E n SG) (hι : ∀ a w, (Λ w).NormBy (ι a w))
  {M : Type} [Group M] [Fintype M] (j : M →* A) (ε : M →* X.Kˣ)

theorem Formalism.L2.Col.representation_asAlgebraHom_sum (a : MonoidAlgebra X.K A) :
    (trRep C Λ ι hι).asAlgebraHom a = ∑ t : A, a.coeff t • trRep C Λ ι hι t := by sorry
