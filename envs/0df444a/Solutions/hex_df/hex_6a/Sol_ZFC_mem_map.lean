-- Prove2me | solution 1 for ZFC.mem_map
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T13:39:29.581564+00:00
-- url     : https://prove2.me/submissions/ef11537d-74f3-4d2d-964c-64bf724543c9

import Definitions.hex_4e.hex_f0.Def_ZFC_image_map


universe u
namespace ZFC

theorem _root_.solution {f : ZFC → ZFC} [Definable₁ f] {x y : ZFC} : y ∈ map f x ↔ ∃ z ∈ x, pair z (f z) = y := by
  exact ZFC.mem_image


end ZFC
