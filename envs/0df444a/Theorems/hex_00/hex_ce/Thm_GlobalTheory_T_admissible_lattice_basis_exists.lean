-- Prove2me | Theorems.hex_00.hex_ce.Thm_GlobalTheory_T_admissible_lattice_basis_exists
-- name    : GlobalTheory.T.admissible_lattice_basis_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:23:55.143543+00:00
-- url     : https://prove2.me/theorems/00ce6a46-0ee7-53c5-9cc6-aac4f7e7471c
-- title:
--   T: admissible lattice basis exists
-- statement:
--   The T construction uses the admissible lattice basis exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissibleLatticeBasisExistsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissibleLatticeBasisExistsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExists
import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_c0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissible_lattice_basis_exists : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (p N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), p.Prime → Nat.Coprime (Ideal.absNorm cc) p → TaylorLogMetric.admitted D N N' L L' → ∃ (r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), TaylorLogMetric.NNBasis D (TaylorLogMetric.tor0 D cc δ) δ p L L' b := by sorry
