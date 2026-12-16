-- Prove2me | Theorems.hex_04.hex_95.Thm_GlobalTheory_T_hostHomToColumnFieldHom_mem_periodLattice_iff
-- name    : GlobalTheory.T.hostHomToColumnFieldHom_mem_periodLattice_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:07:27.764627+00:00
-- url     : https://prove2.me/theorems/0495e14c-d413-59d5-8d0e-c8d4b0046b9e
-- title:
--   T: host Hom To Column Field Hom mem period Lattice iff
-- statement:
--   The T construction uses the host Hom To Column Field Hom mem period Lattice iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HostHomToColumnFieldHomMemPeriodLatticeIffStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HostHomToColumnFieldHomMemPeriodLatticeIffStatement.lean#L7-L8

import Mathlib
import Definitions.hex_93.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HostHomToColumnFieldHomMemPeriodLatticeIff
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_9b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HostHomToColumnFieldHomMemPeriodLatticeIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hostHomToColumnFieldHom_mem_periodLattice_iff : ∀ {D : D7} {X : Fields} (s : Seam D X), s.Ok → ∀ {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) {a b : ℕ} (SS : Finset (HeightOneSpectrum (𝓞 X.E))) (cl : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), ∀ x : HomE D.host.E a b, seamHom s x ∈ perO (ambOf s B χ cD).AA N N' ↔ x ∈ perO (aaOf D cc) (s.lat N) (s.lat N') := by sorry
