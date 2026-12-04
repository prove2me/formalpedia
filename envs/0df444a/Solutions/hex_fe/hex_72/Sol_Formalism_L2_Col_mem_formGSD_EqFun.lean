-- Prove2me | solution 1 for Formalism.L2.Col.mem_formGSD_EqFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:38:20.468404+00:00
-- url     : https://prove2.me/submissions/8cd58654-2ead-448d-a344-c5f7e687cd21

import Mathlib
import Definitions.hex_a0.hex_5e.Def_Formalism_LocalToGlobal_Columns_ColForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas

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
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
namespace Formalism.L2.Col
theorem _root_.solution (φ : DecoSet X.E n ST SG → C.V) :
    φ ∈ (formGSD C Λ).EqFun ↔ ∀ (γ : UF X.E n) (h : ↥Λ.grp) (d : DecoSet X.E n ST SG),
      φ ((γ, (h : GLG X.E n SG)) • d) = ((Λ.chr h : X.Kˣ) : X.K) • C.rho γ (φ d) :=
  ⟨fun H γ h d => H (γ, h) d, fun H a d => H a.1 a.2 d⟩
end Formalism.L2.Col
