-- Prove2me | Theorems.hex_2b.hex_f8.Thm_GlobalTheory_Mem_AwayChar_adelic_ext
-- name    : GlobalTheory.Mem.AwayChar.adelic_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:51:03.494827+00:00
-- url     : https://prove2.me/theorems/2bf843ff-6f7d-5c92-b4d7-b5928c40b849
-- title:
--   Away Char: adelic ext
-- statement:
--   The Away Char construction uses the adelic ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AddCharIsIntegral.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AddCharIsIntegral.lean#L20-L32

import Mathlib
import Definitions.hex_f1.hex_9d.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePsi
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_fc.hex_f2.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWRec
import Definitions.hex_2c.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_FillInstRecEqWj
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AddCharIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AwayChar
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Mem.AwayChar.adelic_ext {n : ℕ} (g h : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (H : ∀ v : HeightOneSpectrum (𝓞 F), bc (prV (E := E) v) g = bc (prV (E := E) v) h) : g = h := by sorry
