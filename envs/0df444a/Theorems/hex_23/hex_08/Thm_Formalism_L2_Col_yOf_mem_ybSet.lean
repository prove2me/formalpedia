-- Prove2me | Theorems.hex_23.hex_08.Thm_Formalism_L2_Col_yOf_mem_ybSet
-- name    : Formalism.L2.Col.yOf_mem_ybSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:30:07.515915+00:00
-- url     : https://prove2.me/theorems/230830ff-a8bb-503e-a09f-80f29092e3b0
-- title:
--   Col: y Of mem yb Set
-- statement:
--   The Col construction uses the y Of mem yb Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsYOfOfMemYbSet.lean#L171-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsYOfOfMemYbSet.lean#L171-L183

import Definitions.hex_6c.hex_81.Def_Formalism_LocalToGlobal_Columns_RefXi1Above
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))

theorem Formalism.L2.Col.yOf_mem_ybSet (hX : X.Ok) (hPr : Pr.Ok) (hQ : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs) {n : ℕ}
    {ST : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E n ST Pr.vGs) (v : ∀ w : Pr.vGs, Fin n → 𝓞 X.E ⧸ w.1.asIdeal) :
    d.1.yOf v ∈ ybSet sel mu cst d.1.N := by sorry
