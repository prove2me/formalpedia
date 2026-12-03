-- Prove2me | solution 1 for Formalism.L2.Col.trRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:21:37.169435+00:00
-- url     : https://prove2.me/submissions/cf5d9bf2-deba-4c25-8aa2-85bda0de7f5b

import Mathlib
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_a0.hex_5e.Def_Formalism_LocalToGlobal_Columns_ColForms
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG) {A : Type} [Group A]
    (ι : A →* GLG X.E n SG) (hι : ∀ a w, (Λ w).NormBy (ι a w)) (a : A) (φ : (formGSD C Λ).EqFun)
    (d : DecoSet X.E n ST SG) :
    ((trRep C Λ ι hι a φ : (formGSD C Λ).EqFun) : DecoSet X.E n ST SG → C.V) d =
      (φ : DecoSet X.E n ST SG → C.V) (((1 : UF X.E n), (ι a)⁻¹) • d) := rfl
end Formalism.L2.Col
