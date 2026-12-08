-- Prove2me | Theorems.hex_18.hex_4e.Thm_Formalism_L2_Col_vdil_row
-- name    : Formalism.L2.Col.vdil_row
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:44:11.353959+00:00
-- url     : https://prove2.me/theorems/184ec7b4-8b63-5e75-96fd-5dcc17c1ec02
-- title:
--   Col: vdil row
-- statement:
--   The Col construction uses the vdil row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L124-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L124-L148

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h

theorem Formalism.L2.Col.vdil_row {g : GL (Fin n) Rv} (hint : ∀ i j, (g : Matrix (Fin n) (Fin n) Rv) i j ∈ 𝒪v) (k : ℤ)
    (H3 : ∀ z ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)),
      (g : Matrix (Fin n) (Fin n) Rv) *ᵥ z - k • z ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE / pE))) :
    ∀ j, ∃ s ∈ 𝒪v, (g : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j - (k : Rv) * (1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j =
      ιv pE * s := by sorry
