-- Prove2me | Theorems.hex_36.hex_bf.Thm_WeilConjectures_Etale_HenselPair_surjective_unitTop_of_mono
-- name    : WeilConjectures.Etale.HenselPair.surjective_unitTop_of_mono
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:09:36.082158+00:00
-- url     : https://prove2.me/theorems/36bfdd28-1881-5dc5-8bab-a5d84b8f7c20
-- title:
--   Surjectivity on global sections over a henselian pair passes to subsheaves
-- statement:
--   Let $(A,I)$ be a henselian pair and $\varphi:F\to G$ a monomorphism of abelian sheaves on $(\operatorname{Spec}A)_{ét}$. If the unit map $F(\operatorname{Spec}A)\to(i^{*}F)(\operatorname{Spec}A/I)$ on global sections, $i:\operatorname{Spec}A/I\to\operatorname{Spec}A$ is surjective for $G$, it is surjective for $F$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e0.hex_5d.Def_WeilConjectures_Etale_HenselianLocallyConstantSections

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.HenselPair
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {A : Type u} [CommRing A] (I : Ideal A)
local notation "𝕏" => Spec (CommRingCat.of A)

theorem WeilConjectures.Etale.HenselPair.surjective_unitTop_of_mono [HenselianRing A I] {F G : SmallEtaleAbelianSheaf 𝕏}
    (φ : F ⟶ G) [Mono φ] (hG : Function.Surjective (unitTop I G)) :
    Function.Surjective (unitTop I F) := by sorry
