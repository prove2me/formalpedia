-- Prove2me | solution 1 for Formalism.L2.Col.Br.coefLast_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:00.029668+00:00
-- url     : https://prove2.me/submissions/6ff5b662-a024-4322-bd27-eab905adf5b8

import Mathlib
import Definitions.hex_a0.hex_5e.Def_Formalism_LocalToGlobal_Columns_ColForms
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_eb.hex_69.Def_Formalism_SizeWindowBrackets_SlopesHypothesisFinitePlaces
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.Br
variable {K : Type} [Field K] {ι : Type} {N n : ℕ} (hN : N = n + 1)
open Classical
namespace Formalism.L2.Col.Br
theorem _root_.solution (b : ι → Fin n → ℕ) (m : ι × Fin N × Fin N →₀ ℕ) :
    coefLast (K := K) hN b (monomial m 1) =
      if IsTop hN b m then monomial (m.comapDomain (upVar hN) (upVar_inj hN).injOn) (1 : K) else 0 := by
  have h : (basisMonomials (ι × Fin N × Fin N) K) m = monomial m 1 := by
    rw [coe_basisMonomials]
  rw [coefLast, ← h, Module.Basis.constr_basis]
end Formalism.L2.Col.Br
