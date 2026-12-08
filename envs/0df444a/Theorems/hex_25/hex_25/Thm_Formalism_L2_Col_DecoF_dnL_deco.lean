-- Prove2me | Theorems.hex_25.hex_25.Thm_Formalism_L2_Col_DecoF_dnL_deco
-- name    : Formalism.L2.Col.DecoF.dnL_deco
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:32:55.737126+00:00
-- url     : https://prove2.me/theorems/25250b68-3c45-5af3-9200-40c5168b1b5c
-- title:
--   Deco F: dn L deco
-- statement:
--   The Deco F construction uses the dn L deco property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoratedFrameDiagonalTwistDecoration.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoratedFrameDiagonalTwistDecoration.lean#L107-L109

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.DecoF.dnL_deco (p : DecoF E n ST SG Q) (P : ST) (hne : conjPrime₂ P.1 ≠ P.1) (hQ : ∀ P' ∈ Q, P' ≠ P.1 ∧ P' ≠ conjPrime₂ P.1)
    (g : Module.Dual (𝓞 E ⧸ P.1.asIdeal) (p.deco.lk P)) : (p.dnL P g).deco = p.deco.dnL P g := by sorry
