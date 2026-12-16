-- Prove2me | Theorems.hex_29.hex_c6.Thm_GlobalTheory_T_adelicPointLattice_mul_rationalGL
-- name    : GlobalTheory.T.adelicPointLattice_mul_rationalGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:20:13.059001+00:00
-- url     : https://prove2.me/theorems/29c61edc-f199-5def-bf46-944715594c76
-- title:
--   T: adelic Point Lattice mul rational GL
-- statement:
--   The T construction uses the adelic Point Lattice mul rational GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicPointLatticeMulRationalGLStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicPointLatticeMulRationalGLStatement.lean#L8-L9

import Mathlib
import Definitions.hex_30.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeMulRationalGL
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_19.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeMulRationalGLStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicPointLattice_mul_rationalGL : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {N : ℕ} (y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (g : GL (Fin N) E) (M : Submodule (𝓞 E) (Fin N → E)), latAd (y * ratA F g) M = latAd y (mvL g M) := by sorry
