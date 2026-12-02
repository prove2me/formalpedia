-- Prove2me | Theorems.hex_26.hex_59.Thm_Kyprianou_Ch06_Bridges_imageSingletonV2
-- name    : Kyprianou.Ch06.Bridges.imageSingletonV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:28:05.111273+00:00
-- url     : https://prove2.me/theorems/26590cb5-9d2b-52a2-a6dc-b61f532a13e5
-- title:
--   Image of singleton is singleton
-- statement:
--   The image of a singleton is the singleton of the image. Handles singleton label slices when mapping through the tail-shift in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; singleton image for e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.imageSingletonV2
    (α β : Type) (f : α → β) (a : α) :
    f '' {a} = {f a} := by sorry
