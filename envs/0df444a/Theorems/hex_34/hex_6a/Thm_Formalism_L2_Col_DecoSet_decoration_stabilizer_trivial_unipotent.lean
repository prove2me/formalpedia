-- Prove2me | Theorems.hex_34.hex_6a.Thm_Formalism_L2_Col_DecoSet_decoration_stabilizer_trivial_unipotent
-- name    : Formalism.L2.Col.DecoSet.decoration_stabilizer_trivial_unipotent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:46:02.239955+00:00
-- url     : https://prove2.me/theorems/346a2780-0006-541f-8d7b-89f1ddee1d47
-- title:
--   Deco Set: decoration stabilizer trivial unipotent
-- statement:
--   The Deco Set construction uses the decoration stabilizer trivial unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L631-L638
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L631-L638

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
open NumberField IsDedekindDomain

theorem Formalism.L2.Col.DecoSet.decoration_stabilizer_trivial_unipotent {X : Fields} (hX : X.Ok) {Pr : Primes X} (hPr : Pr.Ok)
    {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E n ST SG)
    {a : UF X.E n × GLG X.E n SG} (ha : a • d = d) (i : Fin 2) (w : SG) (hw : w.1 ∈ Pr.vG i)
    (hbig : 2 * X.f * n < Pr.g i - 1)
    (hu : IsNilpotent (((a.2 w : GL (Fin n) (𝓞 X.E ⧸ w.1.asIdeal)) :
      Matrix (Fin n) (Fin n) (𝓞 X.E ⧸ w.1.asIdeal)) - 1)) : a = 1 := by sorry
