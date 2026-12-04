-- Prove2me | Theorems.hex_13.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_sf_bc_eq
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.sf_bc_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:21:48.657494+00:00
-- url     : https://prove2.me/theorems/13ea8f61-f130-5a6f-91f9-b368757e3b46
-- title:
--   Local Lattice Bases: sf bc eq
-- statement:
--   The Local Lattice Bases construction uses the sf bc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PKerAtP.lean#L240-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PKerAtP.lean#L240-L248

import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_81.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocW
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms
open Matrix Formalism.UG IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.sf_bc_eq {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (y1 y2 : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (g : GL (Fin n) E) :
    ((bc (prV (E := E) v) (y1⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) g * y2) : GL (Fin n) _) :
      Matrix (Fin n) (Fin n) _) =
      (((bc (prV (E := E) v) y1)⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *
        ((g : Matrix (Fin n) (Fin n) E).map (inclE (F := F) (v.adicCompletion F))) *
        ((bc (prV (E := E) v) y2 : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) := by sorry
