-- Prove2me | Theorems.hex_34.hex_a3.Thm_WeilConjectures_CurveTrace_TrivializingCover_nsmul_id_coeff
-- name    : WeilConjectures.CurveTrace.TrivializingCover.nsmul_id_coeff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T19:14:47.720651+00:00
-- url     : https://prove2.me/theorems/34a31b91-8f4b-5b8a-be9c-011101cd426c
-- title:
--   The coefficient group of a trivializing cover is killed by n
-- statement:
--   If $n\cdot\mathrm{id}_L=0$ for a sheaf $L$ with a trivializing cover $t$, then $n\cdot\mathrm{id}=0$ on the coefficient group $t.M$.
-- source:
--   Auxiliary lemma of this formalization (étale sheaves, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_1a.hex_47.Def_WeilConjectures_CurveTrace_LccCover
import Definitions.hex_fa.hex_fc.Def_WeilConjectures_TraceFormula_FiniteEtaleTrivialization

open WeilConjectures WeilConjectures.TraceFormula WeilConjectures.Etale
open WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale.LocConstU
open WeilConjectures.Etale
variable {U : Scheme.{0}}
variable {L : SmallEtaleAbelianSheaf U}

theorem WeilConjectures.CurveTrace.TrivializingCover.nsmul_id_coeff (t : TrivializingCover L) {n : ℕ} (hn : n • 𝟙 L = 0) :
    n • 𝟙 t.M = 0 := by sorry
