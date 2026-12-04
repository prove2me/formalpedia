-- Prove2me | Theorems.hex_0d.hex_4e.Thm_Formalism_L2_Col_nz_unitary
-- name    : Formalism.L2.Col.nz_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:44:18.444301+00:00
-- url     : https://prove2.me/theorems/0d4eacd6-5847-5ead-858e-feadbbf6ebad
-- title:
--   Col: nz unitary
-- statement:
--   The Col construction uses the nz unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L76-L82

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} [NeZero n]
  {SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.nz_unitary (γ : UF E n) (G : Matrix (Fin n) (Fin n) (𝓞 E))
    (hG : ∀ i j, algebraMap (𝓞 E) E (G i j) = γ.1 (Pi.single j 1) i) (j k : Fin n) :
    ∑ i, star (algebraMap (𝓞 E) E (G i j)) * algebraMap (𝓞 E) E (G i k) = if j = k then 1 else 0 := by sorry
