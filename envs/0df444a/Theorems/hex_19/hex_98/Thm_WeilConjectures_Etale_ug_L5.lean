-- Prove2me | Theorems.hex_19.hex_98.Thm_WeilConjectures_Etale_ug_L5
-- name    : WeilConjectures.Etale.ug_L5
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:22.810438+00:00
-- url     : https://prove2.me/theorems/199871ac-469e-5b5d-b0b9-7b03d785257d
-- title:
--   A composite of canonical identifications along an isomorphism and its section is the identity
-- statement:
--   Let $e:S\cong X$ and $\pi:X\to S$ with $\pi\circ e=1_S$, and $\nu\in\mathbb N$. The composite on $\Lambda_{S,\nu}$ of: $\pi_*$ of ($e^{-1*}$ of constant sheaves, the identification $e_!\cong(e^{-1})^*$ (`shriekIsoOfIso`) and $e_!\cong e_*$ (`clopenIso`)), then $\pi_*e_*\cong(\pi e)_*=1_*\cong\mathrm{id}$, then the unit $\Lambda\to\pi_*\pi^*\Lambda$ and $\pi_*$ of `constIso`, is the identity.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), p. 111 (pseudofunctors: composition isomorphisms with unit and associativity conditions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.TraceFormula.Additivity (shriekIsoOfIso)
set_option backward.isDefEq.respectTransparency.types false
local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp

theorem WeilConjectures.Etale.ug_L5 (ℓ : ℕ) [Fact ℓ.Prime] {S X : Scheme.{0}} (e : S ≅ X) (π : X ⟶ S)
    (hπ : e.hom ≫ π = 𝟙 S) (ν : ℕ) :
    (PF π).map (((smallEtalePullbackConstantIso e.inv).inv.app ((CurveTr.Lseq ℓ).obj ν) ≫ (shriekIsoOfIso e).inv.app ((Const S).obj ((CurveTr.Lseq ℓ).obj ν))) ≫ (ShriekFin.clopenIso e.hom).hom.app ((CurveTr.Dsh ℓ S).obj ν)) ≫ (PC e.hom π).hom.app ((CurveTr.Dsh ℓ S).obj ν) ≫
      eqToHom (congrArg (fun f => (PF f).obj ((CurveTr.Dsh ℓ S).obj ν)) hπ) ≫ (smallEtalePushforwardId S).hom.app ((CurveTr.Dsh ℓ S).obj ν) ≫
      (smallEtalePullbackPushforwardAdjunction π).unit.app ((CurveTr.Dsh ℓ S).obj ν) ≫ (PF π).map (constIso π ((CurveTr.Lseq ℓ).obj ν)).hom = 𝟙 _ := by sorry
